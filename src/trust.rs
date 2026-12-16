//! Trust reports for checked dependent environments. See
//! docs/dependent-core.md. Reports are recomputed from checked declarations;
//! a stored report is only ever compared, never trusted.
use crate::dependent::{self, Declaration, Expr, Id};

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    /// The kernel rejected the environment or a budget was exhausted.
    Kernel(dependent::Error),
    /// A declaration ordinal is out of range.
    Malformed,
    /// A supplied report differs from the recomputed one.
    Mismatch,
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
    /// it, in order: the set to recheck after it changes or is removed.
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
                Expr::Pi(a, b) | Expr::Lam(a, b) | Expr::App(a, b) => stack.extend([a, b]),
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
        let assumptions = transitive
            .iter()
            .copied()
            .filter(|&g| matches!(entries[g].kind, Kind::Axiom | Kind::Parameter))
            .collect();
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
