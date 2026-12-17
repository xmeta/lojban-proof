//! Trust reports for checked dependent environments. See
//! docs/dependent-core.md. Reports are recomputed from checked declarations;
//! a stored report is only ever compared, never trusted.
use crate::dependent::{self, Declaration, Definition, Expr, Id};

/// Upper bound on the total number of ordinals stored across all entries
/// (`direct`, `transitive` and `assumptions`). Reaching it is inconclusive,
/// like any other kernel budget, not a rejection of the environment.
pub const MAX_ENTRIES: usize = 1 << 20;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    /// The kernel rejected the environment or a budget was exhausted.
    Kernel(dependent::Error),
    /// A declaration ordinal is out of range.
    Malformed,
    /// A supplied report differs from the recomputed one.
    Mismatch,
    /// The report would exceed `MAX_ENTRIES`.
    Limit,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Kind {
    /// A postulate whose type is a proposition (sort 0).
    Axiom,
    /// A postulate whose type is not a proposition: an opaque constant.
    Parameter,
    /// A checked definition whose type is a proposition.
    Theorem,
    /// Any other checked definition.
    Definition,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub kind: Kind,
    /// Sort level of the declaration's type.
    pub sort: u32,
    /// Prior declarations referenced in the type or value, sorted.
    pub direct: Vec<usize>,
    /// Every declaration reachable through `direct`, sorted.
    pub transitive: Vec<usize>,
    /// Postulates (axioms and parameters) in `transitive`, sorted. Binders
    /// of Pi and lambda are local and never appear here.
    pub assumptions: Vec<usize>,
}

/// A report computed by `audit` from an environment the kernel accepted.
#[derive(Debug)]
pub struct Report {
    entries: Vec<Entry>,
}

impl Report {
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// The declaration and every declaration that transitively depends on
    /// it, in order: the set to recheck after its type or value is changed
    /// in place. Ordinals must stay the same. This is not a removal set:
    /// `Global` references are positional, so deleting a declaration without
    /// remapping changes what later references denote (see `removal_affected`
    /// and `remove`).
    pub fn affected_by(&self, declaration: usize) -> Result<Vec<usize>, Error> {
        if declaration >= self.entries.len() {
            return Err(Error::Malformed);
        }
        Ok(self
            .entries
            .iter()
            .enumerate()
            .filter_map(|(i, e)| {
                (i == declaration || e.transitive.binary_search(&declaration).is_ok()).then_some(i)
            })
            .collect())
    }

    /// Declarations whose meaning changes if `declaration` is deleted and
    /// the remaining declarations are reused unchanged: the declaration,
    /// every transitive dependent, and every later declaration that refers
    /// to any ordinal at or after it, since those references shift. Use
    /// `remove` to delete with a checked remapping instead.
    pub fn removal_affected(&self, declaration: usize) -> Result<Vec<usize>, Error> {
        if declaration >= self.entries.len() {
            return Err(Error::Malformed);
        }
        Ok(self
            .entries
            .iter()
            .enumerate()
            .filter_map(|(i, e)| {
                let shifted = i > declaration && e.direct.iter().any(|&g| g >= declaration);
                let dependent = e.transitive.binary_search(&declaration).is_ok();
                (i == declaration || shifted || dependent).then_some(i)
            })
            .collect())
    }

    /// True for a checked theorem or definition whose transitive closure
    /// contains no postulate. Postulates themselves are never closed.
    pub fn is_closed(&self, declaration: usize) -> Result<bool, Error> {
        let e = self.entries.get(declaration).ok_or(Error::Malformed)?;
        Ok(matches!(e.kind, Kind::Theorem | Kind::Definition) && e.assumptions.is_empty())
    }
}

/// Check the environment with the kernel, then compute each declaration's
/// classification and dependencies from the checked nodes.
pub fn audit(nodes: &[Expr], declarations: &[Declaration]) -> Result<Report, Error> {
    let sorts = dependent::check_declarations(nodes, declarations).map_err(Error::Kernel)?;
    let mut seen = vec![usize::MAX; nodes.len()];
    let mut stored = 0usize;
    let mut entries: Vec<Entry> = Vec::with_capacity(declarations.len());
    for (ordinal, (decl, &sort)) in declarations.iter().zip(&sorts).enumerate() {
        let mut direct = Vec::new();
        let mut stack: Vec<Id> = decl.value().into_iter().chain([decl.ty()]).collect();
        while let Some(id) = stack.pop() {
            if seen[id] == ordinal {
                continue;
            }
            seen[id] = ordinal;
            match nodes[id] {
                Expr::Global(g) => direct.push(g),
                Expr::Pi(a, b) | Expr::Lam(a, b) | Expr::App(a, b) | Expr::Eq(a, b) => {
                    stack.extend([a, b])
                }
                Expr::Refl(a) => stack.push(a),
                Expr::Transport(m, b, p) => stack.extend([m, b, p]),
                Expr::Sort(_) | Expr::Var(_) => {}
            }
        }
        direct.sort_unstable();
        direct.dedup();
        let mut transitive = direct.clone();
        for &g in &direct {
            // The kernel accepted the prefix, so every reference is earlier.
            transitive.extend_from_slice(&entries[g].transitive);
        }
        transitive.sort_unstable();
        transitive.dedup();
        let assumptions: Vec<usize> = transitive
            .iter()
            .copied()
            .filter(|&g| matches!(entries[g].kind, Kind::Axiom | Kind::Parameter))
            .collect();
        stored = stored
            .checked_add(direct.len() + transitive.len() + assumptions.len())
            .filter(|&n| n <= MAX_ENTRIES)
            .ok_or(Error::Limit)?;
        let kind = match (decl, sort) {
            (Declaration::Postulate { .. }, 0) => Kind::Axiom,
            (Declaration::Postulate { .. }, _) => Kind::Parameter,
            (Declaration::Definition(_), 0) => Kind::Theorem,
            (Declaration::Definition(_), _) => Kind::Definition,
        };
        entries.push(Entry {
            kind,
            sort,
            direct,
            transitive,
            assumptions,
        });
    }
    Ok(Report { entries })
}

/// Recompute the report and require that `claimed` is exactly equal,
/// so an edited, truncated or forged empty report is rejected.
pub fn verify_claim(
    nodes: &[Expr],
    declarations: &[Declaration],
    claimed: &[Entry],
) -> Result<Report, Error> {
    let report = audit(nodes, declarations)?;
    if report.entries != claimed {
        return Err(Error::Mismatch);
    }
    Ok(report)
}

/// A checked environment after removing a declaration and its dependents.
#[derive(Debug)]
pub struct Removed {
    pub nodes: Vec<Expr>,
    pub declarations: Vec<Declaration>,
    /// For each original ordinal, its new ordinal if it was kept.
    pub ordinals: Vec<Option<usize>>,
    pub report: Report,
}

/// Remove `declaration` and every declaration that transitively depends on
/// it, rewrite each `Global` reference to the kept declaration's new
/// ordinal, keep only reachable nodes (in their original relative order),
/// and check and audit the result again from an empty environment. Every
/// kept declaration denotes the same statement and value as before.
pub fn remove(
    nodes: &[Expr],
    declarations: &[Declaration],
    declaration: usize,
) -> Result<Removed, Error> {
    let report = audit(nodes, declarations)?;
    let gone = report.affected_by(declaration)?;
    let mut ordinals = vec![None; declarations.len()];
    let mut next = 0;
    for (i, slot) in ordinals.iter_mut().enumerate() {
        if gone.binary_search(&i).is_err() {
            *slot = Some(next);
            next += 1;
        }
    }
    let kept: Vec<Declaration> = declarations
        .iter()
        .enumerate()
        .filter_map(|(i, &d)| ordinals[i].map(|_| d))
        .collect();
    // Mark nodes reachable from kept declarations. Children are earlier.
    let mut live = vec![false; nodes.len()];
    for d in &kept {
        live[d.ty()] = true;
        if let Some(v) = d.value() {
            live[v] = true;
        }
    }
    for id in (0..nodes.len()).rev() {
        if live[id] {
            match nodes[id] {
                Expr::Pi(a, b) | Expr::Lam(a, b) | Expr::App(a, b) | Expr::Eq(a, b) => {
                    live[a] = true;
                    live[b] = true;
                }
                Expr::Refl(a) => live[a] = true,
                Expr::Transport(m, b, p) => {
                    live[m] = true;
                    live[b] = true;
                    live[p] = true;
                }
                _ => {}
            }
        }
    }
    let mut map = vec![usize::MAX; nodes.len()];
    let mut out = Vec::new();
    for (id, &node) in nodes.iter().enumerate() {
        if !live[id] {
            continue;
        }
        map[id] = out.len();
        out.push(match node {
            // Reachable from a kept declaration, so the target is kept.
            Expr::Global(g) => Expr::Global(ordinals[g].ok_or(Error::Malformed)?),
            Expr::Pi(a, b) => Expr::Pi(map[a], map[b]),
            Expr::Lam(a, b) => Expr::Lam(map[a], map[b]),
            Expr::App(a, b) => Expr::App(map[a], map[b]),
            Expr::Eq(a, b) => Expr::Eq(map[a], map[b]),
            Expr::Refl(a) => Expr::Refl(map[a]),
            Expr::Transport(m, b, p) => Expr::Transport(map[m], map[b], map[p]),
            leaf => leaf,
        });
    }
    let declarations: Vec<Declaration> = kept
        .iter()
        .map(|d| match *d {
            Declaration::Postulate { ty } => Declaration::Postulate { ty: map[ty] },
            Declaration::Definition(d) => Declaration::Definition(Definition {
                ty: map[d.ty],
                value: map[d.value],
            }),
        })
        .collect();
    let report = audit(&out, &declarations)?;
    Ok(Removed {
        nodes: out,
        declarations,
        ordinals,
        report,
    })
}
