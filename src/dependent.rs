//! Experimental, closed dependent definitions. See docs/dependent-core.md.
use Expr::*;
pub type Id = usize;

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Expr {
    Sort(u32),
    Var(usize),
    Global(usize),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
    /// Homogeneous equality; both operands must have convertible inferred types.
    Eq(Id, Id),
    /// Reflexivity witness for a well-typed operand.
    Refl(Id),
    /// Endpoint-dependent equality transport: motive, base, equality proof.
    Transport(Id, Id, Id),
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct Definition {
    pub ty: Id,
    pub value: Id,
}

/// A global declaration. A postulate has only a type: it is an explicit,
/// unproved assumption and is never unfolded during conversion.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Declaration {
    Postulate { ty: Id },
    Definition(Definition),
}

impl Declaration {
    pub fn ty(&self) -> Id {
        match *self {
            Declaration::Postulate { ty } => ty,
            Declaration::Definition(d) => d.ty,
        }
    }
    pub fn value(&self) -> Option<Id> {
        match *self {
            Declaration::Postulate { .. } => None,
            Declaration::Definition(d) => Some(d.value),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Limit,
    Malformed,
    Unbound,
    ExpectedSort,
    ExpectedFunction,
    Mismatch,
}
use Error::*;
type Result<T> = std::result::Result<T, Error>;

const INPUT: usize = 4096;
/// Most nodes, and most declarations, one environment may hold.
pub const MAX_INPUT: usize = INPUT;
const STORAGE: usize = 32768;
const DEPTH: usize = 96;
const WORK: usize = 100_000;

/// Validate a sequence in order. No declaration can refer to itself or a
/// later declaration, even through a shared expression.
pub fn check(nodes: &[Expr], definitions: &[Definition]) -> Result<()> {
    check_with(nodes, definitions, |_| {})
}

/// Return the sort level of each checked declaration's type, in order.
/// A level of zero denotes a proposition; nonzero denotes a typed
/// definition, not a theorem of that proposition.
pub fn check_classified(nodes: &[Expr], definitions: &[Definition]) -> Result<Vec<u32>> {
    let mut sorts = Vec::new();
    check_with(nodes, definitions, |sort| sorts.push(sort))?;
    Ok(sorts)
}

/// Validate definitions and explicit postulates in order and return the
/// sort level of each declaration's type. A postulate is accepted when its
/// type has a sort; nothing about its truth is checked. Callers must report
/// postulate dependencies (see `crate::trust`) rather than treat results
/// that use them as closed theorems.
pub fn check_declarations(nodes: &[Expr], declarations: &[Declaration]) -> Result<Vec<u32>> {
    let mut sorts = Vec::new();
    check_all(
        nodes,
        declarations.iter().copied(),
        declarations.len(),
        None,
        |_, sort| sorts.push(sort),
    )?;
    Ok(sorts)
}

fn check_with(
    nodes: &[Expr],
    definitions: &[Definition],
    mut on_checked: impl FnMut(u32),
) -> Result<()> {
    let declarations = definitions.iter().map(|&d| Declaration::Definition(d));
    check_all(nodes, declarations, definitions.len(), None, |_, sort| {
        on_checked(sort)
    })
}

fn check_all(
    nodes: &[Expr],
    declarations: impl Iterator<Item = Declaration>,
    count: usize,
    universes: Option<crate::universe::Context>,
    mut on_checked: impl FnMut(&Kernel, u32),
) -> Result<()> {
    if nodes.len() > INPUT || count > INPUT {
        return Err(Limit);
    }
    for (id, node) in nodes.iter().enumerate() {
        match *node {
            Pi(a, b) | Lam(a, b) | App(a, b) | Eq(a, b) if a >= id || b >= id => {
                return Err(Malformed)
            }
            Refl(a) if a >= id => return Err(Malformed),
            Transport(m, b, p) if m >= id || b >= id || p >= id => return Err(Malformed),
            _ => {}
        }
    }
    let mut k = Kernel {
        nodes: nodes.to_vec(),
        globals: Vec::new(),
        locals: Vec::new(),
        fuel: WORK,
        universes,
    };
    for decl in declarations {
        // Never let submitted IDs address generated intermediate expressions.
        if decl.ty() >= nodes.len() || decl.value().is_some_and(|v| v >= nodes.len()) {
            return Err(Malformed);
        }
        let sort = k.sort(decl.ty(), 0)?;
        if let Some(value) = decl.value() {
            let actual = k.infer(value, 0)?;
            k.equal(actual, decl.ty(), 0)?;
        }
        k.globals.push(decl);
        on_checked(&k, sort);
    }
    Ok(())
}

// Called only through universe::check, which validates every level and
// maps every Sort to an invocation-private level ID.
pub(crate) fn check_symbolic(
    nodes: &[Expr],
    definitions: &[Definition],
    ctx: crate::universe::Context,
) -> Result<Vec<crate::universe::SortClass>> {
    let mut sorts = Vec::new();
    check_all(
        nodes,
        definitions.iter().copied().map(Declaration::Definition),
        definitions.len(),
        Some(ctx),
        |k, sort| {
            sorts.push(
                k.universes
                    .as_ref()
                    .expect("symbolic context")
                    .classify(sort),
            );
        },
    )?;
    Ok(sorts)
}

/// Internal search hint only. The caller supplies a previously checked
/// declaration prefix and an arena whose original nodes are unchanged.
/// This is not a replacement for check_declarations or trust::audit.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ApplicationProbe {
    Match,
    Extend,
    Dead,
}

pub(crate) fn probe_application(
    nodes: &[Expr],
    declarations: &[Declaration],
    goal: Id,
    value: Id,
    may_extend: bool,
) -> Result<ApplicationProbe> {
    if nodes.len() > INPUT || declarations.len() >= INPUT {
        return Err(Limit);
    }
    if goal >= nodes.len() || value >= nodes.len() {
        return Err(Malformed);
    }
    let mut k = Kernel {
        nodes: nodes.to_vec(),
        globals: declarations.to_vec(),
        locals: Vec::new(),
        fuel: WORK,
        universes: None,
    };
    let actual = match k.infer(value, 0) {
        Ok(ty) => ty,
        Err(Unbound | ExpectedSort | ExpectedFunction | Mismatch) => {
            return Ok(ApplicationProbe::Dead);
        }
        Err(e) => return Err(e),
    };
    match k.equal(actual, goal, 0) {
        Ok(()) => return Ok(ApplicationProbe::Match),
        Err(Mismatch) => {}
        Err(e) => return Err(e),
    }
    if may_extend {
        let head = k.whnf(actual, 0)?;
        if matches!(k.nodes[head], Pi(..)) {
            return Ok(ApplicationProbe::Extend);
        }
    }
    Ok(ApplicationProbe::Dead)
}

struct Kernel {
    nodes: Vec<Expr>,
    globals: Vec<Declaration>,
    locals: Vec<Id>,
    fuel: usize,
    universes: Option<crate::universe::Context>,
}

#[derive(Clone, Copy)]
enum Edit {
    Lift(usize),
    Substitute(Id),
}

impl Kernel {
    fn step(&mut self, depth: usize) -> Result<()> {
        if depth >= DEPTH {
            return Err(Limit);
        }
        self.fuel = self.fuel.checked_sub(1).ok_or(Limit)?;
        Ok(())
    }

    fn add(&mut self, node: Expr) -> Result<Id> {
        let id = self.nodes.len();
        if id >= STORAGE {
            return Err(Limit);
        }
        self.nodes.push(node);
        Ok(id)
    }

    fn edit(&mut self, id: Id, op: Edit, cutoff: usize, depth: usize) -> Result<Id> {
        self.step(depth)?;
        let node = self.nodes[id];
        match node {
            Var(i) if i >= cutoff => match op {
                Edit::Lift(n) => self.add(Var(i.checked_add(n).ok_or(Limit)?)),
                Edit::Substitute(x) if i == cutoff => {
                    if cutoff == 0 {
                        Ok(x)
                    } else {
                        self.edit(x, Edit::Lift(cutoff), 0, depth + 1)
                    }
                }
                Edit::Substitute(_) => self.add(Var(i - 1)),
            },
            Pi(a, b) | Lam(a, b) | App(a, b) | Eq(a, b) => {
                let left = self.edit(a, op, cutoff, depth + 1)?;
                let inner = cutoff + usize::from(matches!(node, Pi(..) | Lam(..)));
                let right = self.edit(b, op, inner, depth + 1)?;
                if (a, b) == (left, right) {
                    return Ok(id);
                }
                self.add(match node {
                    Pi(..) => Pi(left, right),
                    Lam(..) => Lam(left, right),
                    Eq(..) => Eq(left, right),
                    _ => App(left, right),
                })
            }
            Transport(m, b, p) => {
                let motive = self.edit(m, op, cutoff, depth + 1)?;
                let base = self.edit(b, op, cutoff, depth + 1)?;
                let proof = self.edit(p, op, cutoff, depth + 1)?;
                if (m, b, p) == (motive, base, proof) {
                    Ok(id)
                } else {
                    self.add(Transport(motive, base, proof))
                }
            }
            Refl(a) => {
                let child = self.edit(a, op, cutoff, depth + 1)?;
                if child == a {
                    Ok(id)
                } else {
                    self.add(Refl(child))
                }
            }
            _ => Ok(id),
        }
    }

    fn whnf(&mut self, mut id: Id, depth: usize) -> Result<Id> {
        loop {
            self.step(depth)?;
            match self.nodes[id] {
                Global(i) => match self.globals.get(i).ok_or(Unbound)?.value() {
                    Some(value) => id = value,
                    // A postulate is an opaque neutral head.
                    None => return Ok(id),
                },
                App(f, x) => {
                    let head = self.whnf(f, depth + 1)?;
                    match self.nodes[head] {
                        Lam(_, body) => id = self.edit(body, Edit::Substitute(x), 0, depth + 1)?,
                        _ if f == head => return Ok(id),
                        _ => return self.add(App(head, x)),
                    }
                }
                Transport(_, base, proof) => {
                    let head = self.whnf(proof, depth + 1)?;
                    if matches!(self.nodes[head], Refl(_)) {
                        id = base;
                    } else {
                        return Ok(id);
                    }
                }
                _ => return Ok(id),
            }
        }
    }

    fn equal(&mut self, a: Id, b: Id, depth: usize) -> Result<()> {
        self.step(depth)?;
        if a == b {
            return Ok(());
        }
        let l = self.whnf(a, depth + 1)?;
        let r = self.whnf(b, depth + 1)?;
        match (self.nodes[l], self.nodes[r]) {
            (x, y) if x == y => Ok(()),
            (Sort(a), Sort(b)) if self.universes.as_ref().is_some_and(|ctx| ctx.equal(a, b)) => {
                Ok(())
            }
            (Pi(a, b), Pi(c, d))
            | (Lam(a, b), Lam(c, d))
            | (App(a, b), App(c, d))
            | (Eq(a, b), Eq(c, d)) => {
                self.equal(a, c, depth + 1)?;
                self.equal(b, d, depth + 1)
            }
            (Refl(a), Refl(b)) => self.equal(a, b, depth + 1),
            (Transport(m, b, p), Transport(n, c, q)) => {
                self.equal(m, n, depth + 1)?;
                self.equal(b, c, depth + 1)?;
                self.equal(p, q, depth + 1)
            }
            _ => Err(Mismatch),
        }
    }

    fn sort(&mut self, id: Id, depth: usize) -> Result<u32> {
        let ty = self.infer(id, depth + 1)?;
        let head = self.whnf(ty, depth + 1)?;
        match self.nodes[head] {
            Sort(i) => Ok(i),
            _ => Err(ExpectedSort),
        }
    }

    fn infer(&mut self, id: Id, depth: usize) -> Result<Id> {
        self.step(depth)?;
        match self.nodes[id] {
            Sort(i) => {
                let next = if let Some(ctx) = &mut self.universes {
                    ctx.succ(i)?
                } else {
                    i.checked_add(1).ok_or(Limit)?
                };
                self.add(Sort(next))
            }
            Global(i) => Ok(self.globals.get(i).ok_or(Unbound)?.ty()),
            Var(i) => {
                let ty = *self.locals.iter().rev().nth(i).ok_or(Unbound)?;
                self.edit(ty, Edit::Lift(i + 1), 0, depth + 1)
            }
            Pi(a, b) => {
                let i = self.sort(a, depth + 1)?;
                self.locals.push(a);
                let j = self.sort(b, depth + 1);
                self.locals.pop();
                let j = j?;
                let level = if let Some(ctx) = &mut self.universes {
                    ctx.imax(i, j)?
                } else if j == 0 {
                    0
                } else {
                    i.max(j)
                };
                self.add(Sort(level))
            }
            Lam(a, b) => {
                self.sort(a, depth + 1)?;
                self.locals.push(a);
                let result = self.infer(b, depth + 1);
                self.locals.pop();
                self.add(Pi(a, result?))
            }
            Eq(a, b) => {
                let left = self.infer(a, depth + 1)?;
                let right = self.infer(b, depth + 1)?;
                self.equal(left, right, depth + 1)?;
                self.sort(left, depth + 1)?;
                self.add(Sort(0))
            }
            Refl(a) => {
                let ty = self.infer(a, depth + 1)?;
                self.sort(ty, depth + 1)?;
                self.add(Eq(a, a))
            }
            Transport(motive, base, proof) => {
                // Recover endpoints from the checked proof's type, never
                // from caller-supplied endpoint or universe metadata.
                let pt = self.infer(proof, depth + 1)?;
                let pt = self.whnf(pt, depth + 1)?;
                let Eq(a, b) = self.nodes[pt] else {
                    return Err(Mismatch);
                };
                let mt = self.infer(motive, depth + 1)?;
                let mt = self.whnf(mt, depth + 1)?;
                let Pi(domain, codomain) = self.nodes[mt] else {
                    return Err(ExpectedFunction);
                };
                let at = self.infer(a, depth + 1)?;
                self.equal(at, domain, depth + 1)?;
                let bt = self.infer(b, depth + 1)?;
                self.equal(bt, domain, depth + 1)?;
                // The codomain is under one binder; WHNF must be a
                // universe Sort, not an arbitrary value at either endpoint.
                let codomain = self.whnf(codomain, depth + 1)?;
                if !matches!(self.nodes[codomain], Sort(_)) {
                    return Err(ExpectedSort);
                }
                let source = self.add(App(motive, a))?;
                let target = self.add(App(motive, b))?;
                self.sort(source, depth + 1)?;
                self.sort(target, depth + 1)?;
                let actual = self.infer(base, depth + 1)?;
                self.equal(actual, source, depth + 1)?;
                Ok(target)
            }
            App(f, x) => {
                let ty = self.infer(f, depth + 1)?;
                let head = self.whnf(ty, depth + 1)?;
                let Pi(domain, body) = self.nodes[head] else {
                    return Err(ExpectedFunction);
                };
                let actual = self.infer(x, depth + 1)?;
                self.equal(actual, domain, depth + 1)?;
                self.edit(body, Edit::Substitute(x), 0, depth + 1)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kernel(nodes: Vec<Expr>) -> Kernel {
        Kernel {
            nodes,
            globals: vec![],
            locals: vec![],
            fuel: WORK,
            universes: None,
        }
    }

    #[test]
    fn substitution_under_lambda_lifts_free_variables() {
        // [0 := Var 1] (λ Var 0. ((Var 1 Var 0) Var 2))
        //   = λ Var 1. ((Var 2 Var 0) Var 1)
        let mut k = kernel(vec![
            Var(0),
            Var(1),
            Var(2),
            App(1, 0),
            App(3, 2),
            Lam(0, 4),
            App(2, 0),
            App(6, 1),
            Lam(1, 7),
        ]);
        let result = k.edit(5, Edit::Substitute(1), 0, 0).unwrap();
        k.equal(result, 8, 0).unwrap();
        assert_eq!(k.equal(result, 5, 0), Err(Mismatch));
    }

    #[test]
    fn budget_boundaries_are_inclusive_in_count() {
        let mut k = kernel(vec![Sort(0); STORAGE - 1]);
        assert_eq!(k.add(Sort(1)), Ok(STORAGE - 1));
        assert_eq!(k.add(Sort(1)), Err(Limit));
        assert_eq!(k.step(DEPTH - 1), Ok(()));
        assert_eq!(k.step(DEPTH), Err(Limit));
        k.fuel = 1;
        assert_eq!(k.whnf(0, 0), Ok(0));
        assert_eq!(k.whnf(0, 0), Err(Limit));
    }
}
