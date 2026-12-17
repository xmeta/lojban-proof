//! Lean rendering and a bounded proof candidate for the shared Pi fragment.
use crate::ast::{error, Kind, Result};
use crate::ir::*;
use lojban_proof::shared_ir::{Arena, Definition, Error, Expr, Id};
use std::fmt::Write;

fn limit() -> crate::ast::Diagnostic {
    error(Kind::Limit, 0..0, "proof/render resource limit")
}
fn bad() -> crate::ast::Diagnostic {
    error(Kind::Type, 0..0, "invalid statement selection or IR")
}

pub fn render(f: &F) -> Result<String> {
    fn go(f: &F, out: &mut String, depth: usize, fuel: &mut usize) -> Result<()> {
        if depth >= MAX_DEPTH || *fuel == 0 || out.len() > 65536 {
            return Err(limit());
        }
        *fuel -= 1;
        match f.as_ref() {
            Formula::Atom(a) => {
                write!(out, "({}", a.predicate.lean()).unwrap();
                for s in &a.arguments {
                    write!(out, " {}", s.lean()).unwrap();
                }
                out.push(')');
            }
            Formula::Equality(a, b) => {
                write!(out, "({} = {})", a.lean(), b.lean()).unwrap();
            }
            Formula::Arrow(a, b) => {
                out.push('(');
                go(a, out, depth + 1, fuel)?;
                out.push_str(" -> ");
                go(b, out, depth + 1, fuel)?;
                out.push(')');
            }
            Formula::Quant(q, b, f) => {
                match q {
                    Quantifier::All => write!(out, "(∀ (b{} : {}), ", b.id, b.ty.lean()).unwrap(),
                    Quantifier::Exists => {
                        write!(out, "(Exists (fun (b{} : {}) => ", b.id, b.ty.lean()).unwrap()
                    }
                }
                go(f, out, depth + 1, fuel)?;
                out.push(')');
                if *q == Quantifier::Exists {
                    out.push(')');
                }
            }
        }
        if out.len() > 65536 {
            return Err(limit());
        }
        Ok(())
    }
    let mut out = String::new();
    go(f, &mut out, 0, &mut 100000)?;
    Ok(out)
}

// This is only a candidate. Lean verification is performed by the pinned runner.
pub fn lean_candidate(doc: &Document, index: usize) -> Result<String> {
    let f = &doc.statements.get(index).ok_or_else(bad)?.formula;
    let env = &doc.revision.environment;
    let mut out=String::from("set_option debug.skipKernelTC false\nset_option warningAsError true\nset_option linter.unusedVariables false\nset_option maxHeartbeats 100000\ntheorem flpTheorem");
    for d in env.domains() {
        write!(out, " ({} : Type)", d.lean()).unwrap();
    }
    let params = env.parameters();
    for (i, (_, t)) in params.iter().enumerate() {
        write!(out, " (p{i} : {})", t.lean()).unwrap();
    }
    writeln!(out, " : {} := by", render(f)?).unwrap();
    let mut individuals: Vec<(String, Domain)> = params
        .iter()
        .enumerate()
        .filter_map(|(i, (_, t))| match t {
            Ty::Individual(d) => Some((format!("p{i}"), *d)),
            _ => None,
        })
        .collect();
    let mut goal = f.clone();
    let mut hypotheses: Vec<(usize, F)> = Vec::new();
    let mut n = 0;
    loop {
        if n >= MAX_DEPTH {
            return Err(limit());
        }
        let mut matched = None;
        for (i, h) in hypotheses.iter().rev() {
            if alpha_equal(h, &goal)? {
                matched = Some(*i);
                break;
            }
        }
        if let Some(i) = matched {
            writeln!(out, "  exact h{i}").unwrap();
            break;
        }
        match goal.as_ref() {
            Formula::Arrow(a, b) => {
                writeln!(out, "  intro h{n}").unwrap();
                // Keep identity proofs direct. Otherwise eliminate a single
                // explicit existential premise; Lean checks the destructuring
                // and all subsequent uses of the witness.
                if let Formula::Quant(Quantifier::Exists, binder, _) = a.as_ref() {
                    if !alpha_equal(a, b)? {
                        writeln!(out, "  obtain ⟨w{n}, e{n}⟩ := h{n}").unwrap();
                        if let Ty::Individual(d) = binder.ty {
                            individuals.push((format!("w{n}"), d));
                        }
                    } else {
                        hypotheses.push((n, a.clone()));
                    }
                } else {
                    hypotheses.push((n, a.clone()));
                }
                goal = b.clone();
            }
            Formula::Quant(Quantifier::All, b, f) => {
                writeln!(out, "  intro b{}", b.id).unwrap();
                if let Ty::Individual(d) = b.ty {
                    individuals.push((format!("b{}", b.id), d));
                }
                goal = f.clone();
            }
            Formula::Quant(Quantifier::Exists, b, f) => {
                let witness = match &b.ty {
                    Ty::Individual(d) => individuals
                        .iter()
                        .rev()
                        .find(|(_, x)| x == d)
                        .map(|(s, _)| s.clone()),
                    Ty::Predicate(ds) => Some(format!(
                        "(fun {} => True)",
                        ds.iter()
                            .map(|d| format!("(_ : {})", d.lean()))
                            .collect::<Vec<_>>()
                            .join(" ")
                    )),
                };
                let Some(w) = witness else {
                    out.push_str("  assumption\n");
                    break;
                };
                writeln!(out, "  refine ⟨{w}, ?_⟩").unwrap();
                goal = f.clone();
            }
            Formula::Equality(..) => {
                out.push_str("  first | rfl | assumption | solve_by_elim [Eq.symm, Eq.trans]\n");
                break;
            }
            Formula::Atom(_) => {
                out.push_str("  first | assumption | solve_by_elim | (subst_vars; assumption) | exact True.intro\n");
                break;
            }
        }
        n += 1;
    }
    out.push_str("#print axioms flpTheorem\n");
    Ok(out)
}

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Verified,
    NotFound,
    Unsupported,
    UnsupportedEquality,
    Limit,
    Rejected,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Domain(Domain),
    Sym(Symbol),
    Hyp(usize),
    Anonymous,
}
struct Lower {
    arena: Arena,
    scope: Vec<Slot>,
    individuals: Vec<(Symbol, Domain)>,
}
type R<T> = std::result::Result<T, Verdict>;
// At most 48 active hypotheses in the existing FLP-1 proof-depth budget.
// The BFS discovers at most 2*MAX_DEPTH+1 vertices and scans at most
// (2*MAX_DEPTH+1)*MAX_DEPTH hypotheses. Use insertion order, not hashes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct EqualityStep {
    hyp: usize,
    to: Symbol,
    reverse: bool,
}

fn equality_path(
    start: Symbol,
    end: Symbol,
    hs: &[F],
    in_domain: impl Fn(Symbol) -> bool,
) -> R<Vec<EqualityStep>> {
    if hs.len() > MAX_DEPTH {
        return Err(Verdict::Limit);
    }
    if !in_domain(start) || !in_domain(end) {
        return Err(Verdict::Rejected);
    }
    let mut visited = vec![(start, None::<(usize, EqualityStep)>)];
    let mut head = 0;
    while head < visited.len() {
        let from = visited[head].0;
        if from == end {
            let mut path = vec![];
            let mut cursor = head;
            while let Some((parent, step)) = visited[cursor].1 {
                path.push(step);
                cursor = parent;
            }
            path.reverse();
            return Ok(path);
        }
        for (hyp, h) in hs.iter().enumerate() {
            let Formula::Equality(a, b) = h.as_ref() else {
                continue;
            };
            let (to, reverse) = if *a == from {
                (*b, false)
            } else if *b == from {
                (*a, true)
            } else {
                continue;
            };
            if !in_domain(to) || visited.iter().any(|(s, _)| *s == to) {
                continue;
            }
            visited.push((to, Some((head, EqualityStep { hyp, to, reverse }))));
        }
        head += 1;
    }
    Err(Verdict::NotFound)
}

impl Lower {
    fn add(&mut self, e: Expr) -> R<Id> {
        self.arena.push(e).map_err(ir_error)
    }
    fn var(&mut self, s: Slot) -> R<Id> {
        let n = self
            .scope
            .iter()
            .rev()
            .position(|x| *x == s)
            .ok_or(Verdict::Rejected)?;
        self.add(Expr::Var(n))
    }
    fn ty(&mut self, t: &Ty) -> R<Id> {
        match t {
            Ty::Individual(d) => self.var(Slot::Domain(*d)),
            Ty::Predicate(ds) => self.pred(ds),
        }
    }
    fn pred(&mut self, ds: &[Domain]) -> R<Id> {
        if let Some((d, rest)) = ds.split_first() {
            let a = self.var(Slot::Domain(*d))?;
            self.scope.push(Slot::Anonymous);
            let b = self.pred(rest)?;
            self.scope.pop();
            self.add(Expr::Pi(a, b))
        } else {
            self.add(Expr::Sort(0))
        }
    }
    fn formula(&mut self, f: &F, depth: usize) -> R<Id> {
        if depth >= MAX_DEPTH {
            return Err(Verdict::Limit);
        }
        match f.as_ref() {
            Formula::Atom(a) => {
                let mut p = self.var(Slot::Sym(a.predicate))?;
                for s in &a.arguments {
                    let x = self.var(Slot::Sym(*s))?;
                    p = self.add(Expr::App(p, x))?;
                }
                Ok(p)
            }
            Formula::Equality(a, b) => {
                let a = self.var(Slot::Sym(*a))?;
                let b = self.var(Slot::Sym(*b))?;
                self.add(Expr::Eq(a, b))
            }
            Formula::Arrow(a, b) => {
                let a = self.formula(a, depth + 1)?;
                self.scope.push(Slot::Anonymous);
                let b = self.formula(b, depth + 1)?;
                self.scope.pop();
                self.add(Expr::Pi(a, b))
            }
            Formula::Quant(Quantifier::All, b, f) => {
                let a = self.ty(&b.ty)?;
                self.scope.push(Slot::Sym(Symbol::Bound(b.id)));
                let b = self.formula(f, depth + 1)?;
                self.scope.pop();
                self.add(Expr::Pi(a, b))
            }
            Formula::Quant(Quantifier::Exists, _, _) => Err(Verdict::Unsupported),
        }
    }
    // Shortest path in the undirected graph of explicit, atomic equality
    // hypotheses. The bound is on scanned hypotheses, not just useful edges.
    // No history, quantified hypotheses, arbitrary predicates or proof search
    // results are added as edges.
    fn individual_domain(&self, sym: Symbol) -> Option<Domain> {
        self.individuals
            .iter()
            .rev()
            .find(|(s, _)| *s == sym)
            .map(|(_, d)| *d)
    }

    fn typed_path(&self, start: Symbol, end: Symbol, hs: &[F]) -> R<(Domain, Vec<EqualityStep>)> {
        let d = self.individual_domain(start).ok_or(Verdict::Rejected)?;
        if self.individual_domain(end) != Some(d) {
            return Err(Verdict::Rejected);
        }
        Ok((
            d,
            equality_path(start, end, hs, |s| self.individual_domain(s) == Some(d))?,
        ))
    }

    fn equality(&mut self, start: Symbol, end: Symbol, hs: &[F]) -> R<Id> {
        let (d, path) = self.typed_path(start, end, hs)?;
        self.path_witness(start, d, path)
    }

    fn path_witness(&mut self, start: Symbol, d: Domain, path: Vec<EqualityStep>) -> R<Id> {
        if path.is_empty() {
            let x = self.var(Slot::Sym(start))?;
            return self.add(Expr::Refl(x));
        }
        let mut witness = None;
        for step in path {
            let edge = self.var(Slot::Hyp(step.hyp))?;
            let edge = if step.reverse {
                // h : to = from. Transport refl(to) in z ↦ z = to.
                let ty = self.var(Slot::Domain(d))?;
                self.scope.push(Slot::Anonymous);
                let body = (|| {
                    let z = self.add(Expr::Var(0))?;
                    let to = self.var(Slot::Sym(step.to))?;
                    self.add(Expr::Eq(z, to))
                })();
                self.scope.pop();
                let motive = self.add(Expr::Lam(ty, body?))?;
                let to = self.var(Slot::Sym(step.to))?;
                let base = self.add(Expr::Refl(to))?;
                self.add(Expr::Transport(motive, base, edge))?
            } else {
                edge
            };
            witness = Some(if let Some(base) = witness {
                // base : start = from, edge : from = to.
                let ty = self.var(Slot::Domain(d))?;
                self.scope.push(Slot::Anonymous);
                let body = (|| {
                    let start = self.var(Slot::Sym(start))?;
                    let z = self.add(Expr::Var(0))?;
                    self.add(Expr::Eq(start, z))
                })();
                self.scope.pop();
                let motive = self.add(Expr::Lam(ty, body?))?;
                self.add(Expr::Transport(motive, base, edge))?
            } else {
                edge
            });
        }
        witness.ok_or(Verdict::NotFound)
    }
    // Match only active atomic hypotheses with the identical resolved
    // predicate and arity. Preflight every argument's typed graph path
    // before allocating a witness: a failed match cannot fill the arena.
    fn atom_by_equality(&mut self, goal: &Atom, hs: &[F]) -> R<Id> {
        if hs.len() > MAX_DEPTH {
            return Err(Verdict::Limit);
        }
        if goal.arguments.len() > 2 {
            return Err(Verdict::Rejected);
        }
        for (i, h) in hs.iter().enumerate().rev() {
            let Formula::Atom(source) = h.as_ref() else {
                continue;
            };
            if source.predicate != goal.predicate || source.arguments.len() != goal.arguments.len()
            {
                continue;
            }
            let mut paths = Vec::new();
            for (&a, &b) in source.arguments.iter().zip(&goal.arguments) {
                match self.typed_path(a, b, hs) {
                    Ok(path) => paths.push(path),
                    Err(Verdict::NotFound) => break,
                    Err(e) => return Err(e),
                }
            }
            if paths.len() != goal.arguments.len() {
                continue;
            }
            let mut witness = self.var(Slot::Hyp(i))?;
            let mut args = source.arguments.clone();
            for (position, (d, path)) in paths.into_iter().enumerate() {
                if path.is_empty() {
                    continue;
                }
                let eq = self.path_witness(args[position], d, path)?;
                let domain = self.var(Slot::Domain(d))?;
                self.scope.push(Slot::Anonymous);
                let body = (|| {
                    let mut p = self.var(Slot::Sym(goal.predicate))?;
                    for (j, &arg) in args.iter().enumerate() {
                        let x = if j == position {
                            self.add(Expr::Var(0))?
                        } else {
                            self.var(Slot::Sym(arg))?
                        };
                        p = self.add(Expr::App(p, x))?;
                    }
                    Ok(p)
                })();
                self.scope.pop();
                let motive = self.add(Expr::Lam(domain, body?))?;
                witness = self.add(Expr::Transport(motive, witness, eq))?;
                args[position] = goal.arguments[position];
            }
            return Ok(witness);
        }
        Err(Verdict::NotFound)
    }
    fn prove(&mut self, f: &F, hs: &mut Vec<F>, depth: usize) -> R<Id> {
        if depth >= MAX_DEPTH {
            return Err(Verdict::Limit);
        }
        for (i, h) in hs.iter().enumerate().rev() {
            if alpha_equal(h, f).map_err(|_| Verdict::Limit)? {
                return self.var(Slot::Hyp(i));
            }
        }
        match f.as_ref() {
            Formula::Arrow(a, b) => {
                let t = self.formula(a, depth + 1)?;
                self.scope.push(Slot::Hyp(hs.len()));
                hs.push(a.clone());
                let body = self.prove(b, hs, depth + 1)?;
                hs.pop();
                self.scope.pop();
                self.add(Expr::Lam(t, body))
            }
            Formula::Quant(Quantifier::All, b, f) => {
                let t = self.ty(&b.ty)?;
                let sym = Symbol::Bound(b.id);
                self.scope.push(Slot::Sym(sym));
                let individual = if let Ty::Individual(d) = b.ty {
                    self.individuals.push((sym, d));
                    true
                } else {
                    false
                };
                let body = self.prove(f, hs, depth + 1);
                if individual {
                    self.individuals.pop();
                }
                self.scope.pop();
                self.add(Expr::Lam(t, body?))
            }
            Formula::Quant(Quantifier::Exists, _, _) => Err(Verdict::Unsupported),
            Formula::Equality(a, b) => self.equality(*a, *b, hs),
            Formula::Atom(a) => self.atom_by_equality(a, hs),
        }
    }
    fn wrap(&mut self, params: &[(Slot, Option<Ty>)], f: &F, proof: bool) -> R<Id> {
        if self.scope.len() >= MAX_DEPTH {
            return Err(Verdict::Limit);
        }
        if let Some(((slot, t), rest)) = params.split_first() {
            let a = match t {
                Some(t) => self.ty(t)?,
                None => self.add(Expr::Sort(1))?,
            };
            self.scope.push(*slot);
            let individual = if let (true, Slot::Sym(s), Some(Ty::Individual(d))) = (proof, slot, t)
            {
                self.individuals.push((*s, *d));
                true
            } else {
                false
            };
            let b = self.wrap(rest, f, proof);
            if individual {
                self.individuals.pop();
            }
            self.scope.pop();
            let b = b?;
            self.add(if proof {
                Expr::Lam(a, b)
            } else {
                Expr::Pi(a, b)
            })
        } else if proof {
            self.prove(f, &mut vec![], 0)
        } else {
            self.formula(f, 0)
        }
    }
}
fn parameters(doc: &Document) -> Vec<(Slot, Option<Ty>)> {
    let env = &doc.revision.environment;
    let mut params: Vec<_> = env
        .domains()
        .into_iter()
        .map(|d| (Slot::Domain(d), None))
        .collect();
    params.extend(
        env.parameters()
            .into_iter()
            .enumerate()
            .map(|(i, (_, t))| (Slot::Sym(Symbol::Param(i)), Some(t))),
    );
    params
}

fn checked_declaration(doc: &Document, index: usize) -> R<(Arena, Definition)> {
    let (arena, ty) = lower_goal(doc, index)?;
    prove_lowered_goal(doc, index, arena, ty)
}

fn prove_lowered_goal(
    doc: &Document,
    index: usize,
    arena: Arena,
    ty: Id,
) -> R<(Arena, Definition)> {
    let f = &doc.statements.get(index).ok_or(Verdict::Rejected)?.formula;
    let mut l = Lower {
        arena,
        scope: vec![],
        individuals: vec![],
    };
    let value = l.wrap(&parameters(doc), f, true)?;
    l.arena.check_closed(ty, value).map_err(ir_error)?;
    Ok((l.arena, Definition { ty, value }))
}

pub fn rust_check(doc: &Document, index: usize) -> Verdict {
    match checked_declaration(doc, index) {
        Ok(_) => Verdict::Verified,
        Err(v) => v,
    }
}

/// Export exactly the selected, elaborated source statement's checked proof.
/// The certificate proves the IR; source identity must be established by
/// re-elaborating the original source/environment, not trusting a filename.
pub fn certificate(doc: &Document, index: usize) -> R<Vec<u8>> {
    let (goal, ty) = lower_goal(doc, index)?;
    let extended = has_equality(&goal);
    let (arena, decl) = prove_lowered_goal(doc, index, goal, ty)?;
    let encode = if extended {
        lojban_proof::certificate::encode_v2
    } else {
        lojban_proof::certificate::encode
    };
    encode(arena.nodes(), &[decl]).map_err(cert_error)
}

const MAGIC: &[u8; 8] = b"LPFLP101";
const MAGIC_V2: &[u8; 8] = b"LPFLP102";
pub const MAX_ENV_BYTES: usize = 32768;
pub const MAX_BOUND_BYTES: usize =
    24 + MAX_ENV_BYTES + crate::ast::MAX_BYTES + lojban_proof::certificate::MAX_BYTES_V2;

fn cert_error(e: lojban_proof::certificate::Error) -> Verdict {
    if e == lojban_proof::certificate::Error::Limit {
        Verdict::Limit
    } else {
        Verdict::Rejected
    }
}

// The caller obtains doc by elaborating exactly source and env in one
// invocation. Rechecking deliberately never calls checked_declaration,
// rust_check, or the proof search.
fn lower_goal(doc: &Document, index: usize) -> R<(Arena, Id)> {
    let f = &doc.statements.get(index).ok_or(Verdict::Rejected)?.formula;
    let mut l = Lower {
        arena: Arena::default(),
        scope: vec![],
        individuals: vec![],
    };
    let goal = l.wrap(&parameters(doc), f, false)?;
    Ok((l.arena, goal))
}

fn has_equality(arena: &Arena) -> bool {
    arena
        .nodes()
        .iter()
        .any(|e| matches!(e, Expr::Eq(..) | Expr::Refl(_) | Expr::Transport(..)))
}

fn reject_equality_artifact(arena: &Arena) -> R<()> {
    if has_equality(arena) {
        Err(Verdict::UnsupportedEquality)
    } else {
        Ok(())
    }
}

/// Check the selected proposition independently of proof synthesis.
pub fn goal_trace(doc: &Document, index: usize) -> R<String> {
    let (mut arena, root) = lower_goal(doc, index)?;
    let prop = arena.push(Expr::Sort(0)).map_err(ir_error)?;
    arena.check_closed(prop, root).map_err(ir_error)?;
    let statement = &doc.statements[index];
    let profile = if arena.nodes().iter().any(|e| matches!(e, Expr::Eq(..))) {
        "FLP-1/v2"
    } else {
        "FLP-1/v1"
    };
    let mut out = format!("{profile}\t{index}\t{:?}\t{root}\n", statement.span);
    for edge in &statement.references {
        writeln!(
            out,
            "reference\t{:?}\t{}\t{:?}",
            edge.span, edge.target.ordinal, edge.target_span
        )
        .unwrap();
    }
    for (id, node) in arena.nodes()[..prop].iter().enumerate() {
        let (tag, args) = match node {
            Expr::Sort(n) => ("Sort", n.to_string()),
            Expr::Var(n) => ("Var", n.to_string()),
            Expr::Pi(a, b) => ("Pi", format!("{a},{b}")),
            Expr::App(a, b) => ("App", format!("{a},{b}")),
            Expr::Eq(a, b) => ("Eq", format!("{a},{b}")),
            Expr::Lam(..) | Expr::Global(_) | Expr::Refl(_) | Expr::Transport(..) => {
                return Err(Verdict::Rejected)
            }
        };
        writeln!(out, "node\t{id}\t{tag}\t{args}").unwrap();
    }
    Ok(out)
}

pub(crate) fn verify_bound(
    doc: &Document,
    index: usize,
    source: &str,
    env: &str,
    bytes: &[u8],
) -> R<()> {
    use lojban_proof::certificate;
    if bytes.len() > MAX_BOUND_BYTES
        || env.len() > MAX_ENV_BYTES
        || source.len() > crate::ast::MAX_BYTES
    {
        return Err(Verdict::Limit);
    }
    if bytes.len() < 24 {
        return Err(Verdict::Rejected);
    }
    let extended = if bytes.starts_with(MAGIC_V2) {
        true
    } else if bytes.starts_with(MAGIC) {
        false
    } else {
        return Err(Verdict::Rejected);
    };
    let max_core = if extended {
        certificate::MAX_BYTES_V2
    } else {
        certificate::MAX_BYTES
    };
    if bytes.len() > 24 + MAX_ENV_BYTES + crate::ast::MAX_BYTES + max_core {
        return Err(Verdict::Limit);
    }
    let field =
        |offset: usize| u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap()) as usize;
    let (e, s, c, i) = (field(8), field(12), field(16), field(20));
    if e > MAX_ENV_BYTES || s > crate::ast::MAX_BYTES || c > max_core {
        return Err(Verdict::Limit);
    }
    if bytes.len() != 24 + e + s + c
        || i != index
        || &bytes[24..24 + e] != env.as_bytes()
        || &bytes[24 + e..24 + e + s] != source.as_bytes()
    {
        return Err(Verdict::Rejected);
    }
    let (arena, goal) = lower_goal(doc, index)?;
    if has_equality(&arena) != extended {
        return Err(Verdict::Rejected);
    }
    let verify = if extended {
        certificate::verify_v2
    } else {
        certificate::verify
    };
    let verified = verify(&bytes[24 + e + s..]).map_err(cert_error)?;
    if !verified
        .matches_closed_goal(arena.nodes(), goal)
        .map_err(cert_error)?
    {
        return Err(Verdict::Rejected);
    }
    Ok(())
}

pub(crate) fn bound_certificate(
    doc: &Document,
    index: usize,
    source: &str,
    env: &str,
) -> R<Vec<u8>> {
    if source.len() > crate::ast::MAX_BYTES || env.len() > MAX_ENV_BYTES {
        return Err(Verdict::Limit);
    }
    let core = certificate(doc, index)?;
    let mut bytes = if core.starts_with(b"LPCORE02") {
        MAGIC_V2
    } else {
        MAGIC
    }
    .to_vec();
    for n in [env.len(), source.len(), core.len(), index] {
        bytes.extend(u32::try_from(n).map_err(|_| Verdict::Limit)?.to_le_bytes());
    }
    bytes.extend(env.as_bytes());
    bytes.extend(source.as_bytes());
    bytes.extend(core);
    verify_bound(doc, index, source, env, &bytes)?;
    Ok(bytes)
}

fn ir_error(error: Error) -> Verdict {
    if error == Error::Limit {
        Verdict::Limit
    } else {
        Verdict::Rejected
    }
}

/// Largest domain size searched for FLP-1 countermodels.
pub const MODEL_SIZE: u8 = 3;

fn model_error(e: lojban_proof::finite_model::Error) -> Verdict {
    use lojban_proof::finite_model::Error;
    match e {
        Error::Limit => Verdict::Limit,
        Error::Unsupported => Verdict::Unsupported,
        Error::InvalidGoal | Error::InvalidModel => Verdict::Rejected,
    }
}

/// Human-readable model: domain sizes, then each parameter by name.
/// Elements are 0-based indices; relations list their true tuples.
fn describe(doc: &Document, model: &[lojban_proof::finite_model::Value]) -> R<String> {
    use lojban_proof::finite_model::Value;
    let env = &doc.revision.environment;
    let domains = env.domains();
    let params = env.parameters();
    if model.len() != domains.len() + params.len() {
        return Err(Verdict::Rejected);
    }
    let size = |d: Domain| -> R<u8> {
        let i = domains
            .iter()
            .position(|x| *x == d)
            .ok_or(Verdict::Rejected)?;
        match model[i] {
            Value::Domain(n) => Ok(n),
            _ => Err(Verdict::Rejected),
        }
    };
    let mut out = String::new();
    for d in &domains {
        out.push_str(&format!("{}\t{}\n", d.lean(), size(*d)?));
    }
    for ((name, ty), value) in params.iter().zip(&model[domains.len()..]) {
        let label = match &name.index {
            Some(i) => format!("{} xi {i}", name.base),
            None => name.base.clone(),
        };
        let shown = match (ty, value) {
            (Ty::Individual(_), Value::Element(x)) => x.to_string(),
            (Ty::Predicate(ds), Value::Relation(cells)) => {
                let (a, b) = (size(ds[0])?, ds.get(1).map(|d| size(*d)).transpose()?);
                let mut tuples = Vec::new();
                for x in 0..a {
                    for y in 0..b.unwrap_or(1) {
                        let bit = u32::from(x) * u32::from(b.unwrap_or(1)) + u32::from(y);
                        if cells >> bit & 1 == 1 {
                            tuples.push(match b {
                                Some(_) => format!("({x},{y})"),
                                None => x.to_string(),
                            });
                        }
                    }
                }
                format!("{{{}}}", tuples.join(","))
            }
            _ => return Err(Verdict::Rejected),
        };
        out.push_str(&format!("{label}\t{shown}\n"));
    }
    Ok(out)
}

const MODEL_MAGIC: &[u8; 8] = b"LPFLP1M1";
// Same layout; the inner goal is statements 0..index-1 -> statement index.
const ASSUMING_MAGIC: &[u8; 8] = b"LPFLP1H1";

/// Whether earlier statements of the document are explicit hypotheses.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Hypotheses {
    None,
    Earlier,
}

/// The goal for a countermodel. With `Earlier`, statements 0..index-1 are
/// explicit antecedents of statement index, so a model refutes it exactly
/// when every earlier statement is true and the selected one is false. The
/// document itself never asserts its statements; this is opt-in.
fn model_goal(doc: &Document, index: usize, hyps: Hypotheses) -> R<(Arena, Id)> {
    if hyps == Hypotheses::None {
        return lower_goal(doc, index);
    }
    let statements = doc.statements.get(..=index).ok_or(Verdict::Rejected)?;
    let (last, earlier) = statements.split_last().ok_or(Verdict::Rejected)?;
    let formula = earlier.iter().rev().fold(last.formula.clone(), |goal, h| {
        F::new(Formula::Arrow(h.formula.clone(), goal))
    });
    let mut l = Lower {
        arena: Arena::default(),
        scope: vec![],
        individuals: vec![],
    };
    let goal = l.wrap(&parameters(doc), &formula, false)?;
    Ok((l.arena, goal))
}
pub const MAX_MODEL_BYTES: usize =
    24 + MAX_ENV_BYTES + crate::ast::MAX_BYTES + lojban_proof::finite_model::MAX_ARTIFACT_BYTES;

fn magic(hyps: Hypotheses) -> &'static [u8; 8] {
    match hyps {
        Hypotheses::None => MODEL_MAGIC,
        Hypotheses::Earlier => ASSUMING_MAGIC,
    }
}

/// Search finite models of the independently lowered goal. The LPFLP1M1
/// envelope binds the exact environment bytes, source bytes and statement
/// index around the generic LPFOM001 model, as LPFLP101 does for proofs:
/// renamed or reordered declarations lower to the same IR, so the IR alone
/// does not identify the named document. The envelope is rechecked against
/// a freshly lowered goal before it is returned.
pub(crate) fn countermodel(
    doc: &Document,
    index: usize,
    source: &str,
    env: &str,
    hyps: Hypotheses,
) -> R<Option<(Vec<u8>, String)>> {
    use lojban_proof::finite_model::{encode_artifact, find, Search};
    if source.len() > crate::ast::MAX_BYTES || env.len() > MAX_ENV_BYTES {
        return Err(Verdict::Limit);
    }
    let (arena, goal) = model_goal(doc, index, hyps)?;
    reject_equality_artifact(&arena)?;
    let params = parameters(doc).len();
    match find(arena.nodes(), goal, params, MODEL_SIZE).map_err(model_error)? {
        Search::RefutedWithModel(model) => {
            let core = encode_artifact(arena.nodes(), goal, &model).map_err(model_error)?;
            let mut bytes = magic(hyps).to_vec();
            for n in [env.len(), source.len(), core.len(), index] {
                bytes.extend(u32::try_from(n).map_err(|_| Verdict::Limit)?.to_le_bytes());
            }
            bytes.extend(env.as_bytes());
            bytes.extend(source.as_bytes());
            bytes.extend(core);
            let report = check_countermodel(doc, index, source, env, &bytes, hyps)?;
            Ok(Some((bytes, report)))
        }
        Search::NoCountermodelWithinBound => Ok(None),
        Search::Limit => Err(Verdict::Limit),
    }
}

/// Recheck an LPFLP1M1 envelope without search: exact environment, source
/// and index, then the inner LPFOM001 model against the goal lowered from
/// the caller's document. Returns the model description.
pub(crate) fn check_countermodel(
    doc: &Document,
    index: usize,
    source: &str,
    env: &str,
    bytes: &[u8],
    hyps: Hypotheses,
) -> R<String> {
    if bytes.len() > MAX_MODEL_BYTES
        || env.len() > MAX_ENV_BYTES
        || source.len() > crate::ast::MAX_BYTES
    {
        return Err(Verdict::Limit);
    }
    if bytes.len() < 24 || !bytes.starts_with(magic(hyps)) {
        return Err(Verdict::Rejected);
    }
    let field =
        |offset: usize| u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap()) as usize;
    let (e, s, c, i) = (field(8), field(12), field(16), field(20));
    if e > MAX_ENV_BYTES
        || s > crate::ast::MAX_BYTES
        || c > lojban_proof::finite_model::MAX_ARTIFACT_BYTES
    {
        return Err(Verdict::Limit);
    }
    if bytes.len() != 24 + e + s + c
        || i != index
        || &bytes[24..24 + e] != env.as_bytes()
        || &bytes[24 + e..24 + e + s] != source.as_bytes()
    {
        return Err(Verdict::Rejected);
    }
    let (arena, goal) = model_goal(doc, index, hyps)?;
    reject_equality_artifact(&arena)?;
    let model =
        lojban_proof::finite_model::verify_artifact(arena.nodes(), goal, &bytes[24 + e + s..])
            .map_err(model_error)?;
    if model.len() != parameters(doc).len() {
        return Err(Verdict::Rejected);
    }
    describe(doc, &model)
}

#[cfg(test)]
mod equality_search_tests {
    use super::*;

    #[test]
    fn path_shortest_deterministic_and_bounded() {
        let s = Symbol::Param;
        let edge = |a, b| F::new(Formula::Equality(s(a), s(b)));
        let hs = vec![edge(1, 0), edge(1, 2), edge(0, 3), edge(3, 2), edge(2, 1)];
        let path = equality_path(s(0), s(2), &hs, |_| true).unwrap();
        assert_eq!(
            path,
            vec![
                EqualityStep {
                    hyp: 0,
                    to: s(1),
                    reverse: true
                },
                EqualityStep {
                    hyp: 1,
                    to: s(2),
                    reverse: false
                },
            ]
        );
        assert_eq!(
            equality_path(s(0), s(2), &hs, |x| x != s(1)).unwrap(),
            vec![
                EqualityStep {
                    hyp: 2,
                    to: s(3),
                    reverse: false
                },
                EqualityStep {
                    hyp: 3,
                    to: s(2),
                    reverse: false
                },
            ]
        );
        assert_eq!(
            equality_path(s(0), s(2), &hs, |x| x != s(2)),
            Err(Verdict::Rejected)
        );
        assert_eq!(
            equality_path(s(0), s(4), &hs, |_| true),
            Err(Verdict::NotFound)
        );
        let max = (0..MAX_DEPTH).map(|i| edge(i, i + 1)).collect::<Vec<_>>();
        assert_eq!(
            equality_path(s(0), s(MAX_DEPTH), &max, |_| true)
                .unwrap()
                .len(),
            MAX_DEPTH
        );
        let mut too_many = max;
        too_many.push(edge(0, 1));
        assert_eq!(
            equality_path(s(0), s(1), &too_many, |_| true),
            Err(Verdict::Limit)
        );
    }
}
