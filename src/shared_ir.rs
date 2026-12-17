//! Shared explicit Pi/Lam/App/Sort representation for the supported fragment.
//! Construction is not verification. See docs/shared-ir.md.
pub use crate::dependent::{Definition, Expr, Id};
use crate::{dependent, Rule, Term, Type, TypeId};

const MAX_NODES: usize = 4096;
const MAX_DEPTH: usize = 64;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Legacy(crate::Error),
    Kernel(dependent::Error),
    Malformed,
    UnknownAtom(u32),
    Limit,
}

/// A bounded, backward-edge arena. Nodes may be open under a binder.
#[derive(Debug, Default)]
pub struct Arena {
    nodes: Vec<Expr>,
}

impl Arena {
    pub fn nodes(&self) -> &[Expr] {
        &self.nodes
    }

    pub fn push(&mut self, node: Expr) -> Result<Id, Error> {
        let id = self.nodes.len();
        if id >= MAX_NODES {
            return Err(Error::Limit);
        }
        match node {
            Expr::Pi(a, b) | Expr::Lam(a, b) | Expr::App(a, b) | Expr::Eq(a, b)
                if a >= id || b >= id =>
            {
                return Err(Error::Malformed);
            }
            Expr::Refl(a) if a >= id => return Err(Error::Malformed),
            Expr::Transport(m, b, p) if m >= id || b >= id || p >= id => {
                return Err(Error::Malformed)
            }
            _ => {}
        }
        self.nodes.push(node);
        Ok(id)
    }

    /// Check a closed declaration in the empty global environment.
    pub fn check_closed(&self, ty: Id, value: Id) -> Result<(), Error> {
        dependent::check(&self.nodes, &[Definition { ty, value }]).map_err(|e| {
            if e == dependent::Error::Limit {
                Error::Limit
            } else {
                Error::Kernel(e)
            }
        })
    }
}

#[derive(Debug)]
pub struct ClosedProof {
    arena: Arena,
    ty: Id,
    value: Id,
}

/// A checked proposition in the implicational fragment, not a proof.
#[derive(Debug)]
pub struct ClosedGoal {
    arena: Arena,
    root: Id,
    atoms: Vec<u32>,
}

impl ClosedGoal {
    pub fn arena(&self) -> &Arena {
        &self.arena
    }
    pub fn root(&self) -> Id {
        self.root
    }
    pub fn atoms(&self) -> &[u32] {
        &self.atoms
    }
}

/// Validate and lower an unproved implication goal. Its closed type
/// is checked against Prop; this is not an inhabitance check.
pub fn lower_implication_goal(
    types: &[Type],
    goal: TypeId,
    atoms: &[u32],
) -> Result<ClosedGoal, Error> {
    if types.len() > MAX_NODES || atoms.len() >= MAX_DEPTH {
        return Err(Error::Limit);
    }
    if goal >= types.len() || atoms.windows(2).any(|p| p[0] >= p[1]) {
        return Err(Error::Malformed);
    }
    for (i, ty) in types.iter().enumerate() {
        match *ty {
            Type::Arrow(a, b) if a >= i || b >= i => return Err(Error::Malformed),
            Type::Atom(a) if atoms.binary_search(&a).is_err() => {
                return Err(Error::UnknownAtom(a));
            }
            _ => {}
        }
    }
    let mut l = Lower {
        arena: Arena::default(),
        types,
        terms: &[],
        atoms,
    };
    let mut root = l.ty(goal, 0, 0)?;
    let prop = l.arena.push(Expr::Sort(0))?;
    for _ in atoms {
        root = l.arena.push(Expr::Pi(prop, root))?;
    }
    l.arena.check_closed(prop, root)?;
    Ok(ClosedGoal {
        arena: l.arena,
        root,
        atoms: atoms.to_vec(),
    })
}

impl ClosedProof {
    pub fn arena(&self) -> &Arena {
        &self.arena
    }

    pub fn declaration(&self) -> Definition {
        Definition {
            ty: self.ty,
            value: self.value,
        }
    }

    pub fn check(&self) -> Result<(), Error> {
        self.arena.check_closed(self.ty, self.value)
    }
}

/// Embed a checked M0 implicational witness into the dependent fragment.
/// The caller supplies a strictly increasing list of explicit proposition
/// parameters; the first parameter is the outermost binder. No atom is
/// silently invented. Legacy input shape and reachable proof annotations
/// are checked before lowering; unreachable nodes are not claimed proved.
/// The returned candidate still requires a dependent-kernel check.
pub fn lower_implication(
    types: &[Type],
    terms: &[Term],
    goal: TypeId,
    root: usize,
    atoms: &[u32],
) -> Result<ClosedProof, Error> {
    if atoms.len() >= MAX_DEPTH {
        return Err(Error::Limit);
    }
    if atoms.windows(2).any(|p| p[0] >= p[1]) {
        return Err(Error::Malformed);
    }
    crate::check(types, terms, goal, root).map_err(|e| {
        if e == crate::Error::Limit {
            Error::Limit
        } else {
            Error::Legacy(e)
        }
    })?;
    // The explicit parameter list covers the entire submitted type arena,
    // including annotations which disappear in the target representation.
    for ty in types {
        if let Type::Atom(a) = *ty {
            if atoms.binary_search(&a).is_err() {
                return Err(Error::UnknownAtom(a));
            }
        }
    }
    let mut l = Lower {
        arena: Arena::default(),
        types,
        terms,
        atoms,
    };
    let mut ty = l.ty(goal, 0, 0)?;
    let mut value = l.term(root, 0, 0)?;
    let prop = l.arena.push(Expr::Sort(0))?;
    for _ in atoms {
        ty = l.arena.push(Expr::Pi(prop, ty))?;
        value = l.arena.push(Expr::Lam(prop, value))?;
    }
    Ok(ClosedProof {
        arena: l.arena,
        ty,
        value,
    })
}

struct Lower<'a> {
    arena: Arena,
    types: &'a [Type],
    terms: &'a [Term],
    atoms: &'a [u32],
}

impl Lower<'_> {
    fn guard(&self, locals: usize, depth: usize) -> Result<(), Error> {
        if depth >= MAX_DEPTH || locals + self.atoms.len() >= MAX_DEPTH {
            Err(Error::Limit)
        } else {
            Ok(())
        }
    }

    fn ty(&mut self, id: Id, locals: usize, depth: usize) -> Result<Id, Error> {
        self.guard(locals, depth)?;
        match self.types[id] {
            Type::Atom(a) => {
                let pos = self
                    .atoms
                    .binary_search(&a)
                    .map_err(|_| Error::UnknownAtom(a))?;
                self.arena
                    .push(Expr::Var(locals + self.atoms.len() - 1 - pos))
            }
            Type::Arrow(a, b) => {
                let domain = self.ty(a, locals, depth + 1)?;
                let body = self.ty(b, locals + 1, depth + 1)?;
                self.arena.push(Expr::Pi(domain, body))
            }
        }
    }

    fn term(&mut self, id: Id, locals: usize, depth: usize) -> Result<Id, Error> {
        self.guard(locals, depth)?;
        let term = self.terms[id];
        match term.rule {
            Rule::Hyp(i) => self.arena.push(Expr::Var(i)),
            Rule::Intro(body) => {
                let Type::Arrow(a, _) = self.types[term.ty] else {
                    return Err(Error::Malformed);
                };
                let domain = self.ty(a, locals, 0)?;
                let body = self.term(body, locals + 1, depth + 1)?;
                self.arena.push(Expr::Lam(domain, body))
            }
            Rule::Apply(f, x) => {
                let f = self.term(f, locals, depth + 1)?;
                let x = self.term(x, locals, depth + 1)?;
                self.arena.push(Expr::App(f, x))
            }
        }
    }
}
