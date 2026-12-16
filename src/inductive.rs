//! Checked signatures for flat, uniform inductive families. See docs/inductive.md.
//! No constants or reduction rules are installed by constructing a signature.
use crate::shared_ir::{Arena, Error, Expr, Id};

/// Only whole parameters and direct recursive fields are expressible.
/// In particular a function with the family in its domain cannot be encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    Parameter(usize),
    Recursive,
}

#[derive(Debug)]
pub struct Signature {
    arena: Arena,
    root: Id,
    parameters: usize,
    constructors: Vec<Vec<Field>>,
}

impl Signature {
    pub fn nodes(&self) -> &[Expr] {
        self.arena.nodes()
    }
    pub fn root(&self) -> Id {
        self.root
    }
}

// Use levels during construction. Convert to indices at each occurrence.
#[derive(Default)]
struct Builder {
    arena: Arena,
    domains: Vec<Id>,
}

impl Builder {
    fn var(&mut self, level: usize) -> Result<Id, Error> {
        let index = self
            .domains
            .len()
            .checked_sub(level + 1)
            .ok_or(Error::Malformed)?;
        self.arena.push(Expr::Var(index))
    }

    fn bind(&mut self, domain: Id) -> usize {
        let level = self.domains.len();
        self.domains.push(domain);
        level
    }

    fn close(&mut self, start: usize, mut body: Id) -> Result<Id, Error> {
        while self.domains.len() > start {
            let dom = self.domains.pop().ok_or(Error::Malformed)?;
            body = self.arena.push(Expr::Pi(dom, body))?;
        }
        Ok(body)
    }

    fn apply(&mut self, level: usize, arg: Id) -> Result<Id, Error> {
        let f = self.var(level)?;
        self.arena.push(Expr::App(f, arg))
    }

    fn fields(&mut self, family: usize, fields: &[Field]) -> Result<usize, Error> {
        let start = self.domains.len();
        for field in fields {
            let level = match *field {
                Field::Parameter(i) if i < family => i,
                Field::Recursive => family,
                _ => return Err(Error::Malformed),
            };
            let ty = self.var(level)?;
            self.bind(ty);
        }
        Ok(start)
    }
}

/// Generate the type of dependent elimination under explicit family and
/// constructor binders. The returned closed type is independently sort-checked.
pub fn signature(parameters: usize, constructors: &[&[Field]]) -> Result<Signature, Error> {
    if parameters > 8 || constructors.len() > 16 || constructors.iter().any(|c| c.len() > 8) {
        return Err(Error::Limit);
    }
    if constructors.is_empty() {
        return Err(Error::Malformed);
    }
    let mut b = Builder::default();
    let universe = b.arena.push(Expr::Sort(1))?;
    for _ in 0..parameters {
        b.bind(universe);
    }
    let family = b.bind(universe);
    for fields in constructors {
        let start = b.fields(family, fields)?;
        let result = b.var(family)?;
        let ctor = b.close(start, result)?;
        b.bind(ctor);
    }
    let domain = b.var(family)?;
    let motive_type = b.arena.push(Expr::Pi(domain, universe))?;
    let motive = b.bind(motive_type);
    for (ordinal, fields) in constructors.iter().enumerate() {
        let start = b.fields(family, fields)?;
        // All original fields precede induction hypotheses.
        for (i, field) in fields.iter().enumerate() {
            if *field == Field::Recursive {
                let arg = b.var(start + i)?;
                let ih = b.apply(motive, arg)?;
                b.bind(ih);
            }
        }
        let mut value = b.var(family + 1 + ordinal)?;
        for i in 0..fields.len() {
            let arg = b.var(start + i)?;
            value = b.arena.push(Expr::App(value, arg))?;
        }
        let result = b.apply(motive, value)?;
        let case = b.close(start, result)?;
        b.bind(case);
    }
    let ty = b.var(family)?;
    let x = b.bind(ty);
    let arg = b.var(x)?;
    let result = b.apply(motive, arg)?;
    let root = b.close(0, result)?;
    let sort = b.arena.push(Expr::Sort(2))?;
    b.arena.check_closed(sort, root)?;
    Ok(Signature {
        arena: b.arena,
        root,
        parameters,
        constructors: constructors.iter().map(|c| c.to_vec()).collect(),
    })
}

/// A position in the external context or a strictly earlier constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Argument {
    Local(usize),
    Child(usize),
}

#[derive(Debug, Clone)]
pub struct Constructor {
    pub tag: usize,
    pub arguments: Vec<Argument>,
}

/// Symbolic one-step elimination: apply case tag to the original arguments,
/// followed by recursive calls at exactly the listed child positions.
#[derive(Debug, PartialEq, Eq)]
pub struct Case<'a> {
    pub tag: usize,
    pub arguments: &'a [Argument],
    pub calls: Vec<usize>,
}

/// All indices belong to one checked family instance and local context.
#[derive(Debug)]
pub struct Values<'a> {
    terms: &'a [Constructor],
    classes: Vec<usize>,
}

impl Signature {
    /// Each local is bound at the indicated type parameter. No local is
    /// assumed to inhabit the carrier. Check the entire submitted arena.
    pub fn values<'a>(
        &self,
        locals: &[usize],
        terms: &'a [Constructor],
    ) -> Result<Values<'a>, Error> {
        use std::collections::BTreeMap;
        if locals.len() > crate::MAX_NODES || terms.len() > crate::MAX_NODES {
            return Err(Error::Limit);
        }
        if locals.iter().any(|p| *p >= self.parameters) {
            return Err(Error::Malformed);
        }
        let mut classes = Vec::with_capacity(terms.len());
        let mut intern = BTreeMap::new();
        for (id, term) in terms.iter().enumerate() {
            let fields = self.constructors.get(term.tag).ok_or(Error::Malformed)?;
            if fields.len() != term.arguments.len() {
                return Err(Error::Malformed);
            }
            let mut args = Vec::with_capacity(fields.len());
            for (field, arg) in fields.iter().zip(&term.arguments) {
                args.push(match (*field, *arg) {
                    (Field::Parameter(p), Argument::Local(i)) if locals.get(i) == Some(&p) => *arg,
                    (Field::Recursive, Argument::Child(i)) if i < id => Argument::Child(classes[i]),
                    _ => return Err(Error::Malformed),
                });
            }
            classes.push(*intern.entry((term.tag, args)).or_insert(id));
        }
        Ok(Values { terms, classes })
    }
}

impl Values<'_> {
    /// Syntactic constructor equality modulo sharing, with rigid locals.
    pub fn same(&self, left: usize, right: usize) -> Result<bool, Error> {
        Ok(self.classes.get(left).ok_or(Error::Malformed)?
            == self.classes.get(right).ok_or(Error::Malformed)?)
    }

    pub fn case(&self, id: usize) -> Result<Case<'_>, Error> {
        let term = self.terms.get(id).ok_or(Error::Malformed)?;
        let calls = term
            .arguments
            .iter()
            .filter_map(|a| match a {
                Argument::Child(i) => Some(*i),
                Argument::Local(_) => None,
            })
            .collect();
        Ok(Case {
            tag: term.tag,
            arguments: &term.arguments,
            calls,
        })
    }
}

/// Specialize dependent elimination to a finite constructor value. The
/// result abstracts over the original parameters, carrier, constructors,
/// motive and cases, followed by the supplied local parameter values.
impl Signature {
    pub fn eliminate(
        &self,
        locals: &[usize],
        terms: &[Constructor],
        root: usize,
    ) -> Result<(Arena, crate::shared_ir::Definition), Error> {
        let values = self.values(locals, terms)?;
        if root >= terms.len() {
            return Err(Error::Malformed);
        }
        let mut b = Builder::default();
        // Reuse exactly the domains checked by signature(), omitting its
        // final arbitrary scrutinee. Indices stay relative to each prefix.
        for &node in self.nodes() {
            b.arena.push(node)?;
        }
        let ctor = self.parameters + 1;
        let motive = ctor + self.constructors.len();
        let local = motive + 1 + self.constructors.len();
        let mut body = self.root;
        for _ in 0..local {
            let Expr::Pi(domain, next) = self.nodes()[body] else {
                return Err(Error::Malformed);
            };
            b.bind(domain);
            body = next;
        }
        for &parameter in locals {
            let ty = b.var(parameter)?;
            b.bind(ty);
        }
        // Ignore unrelated (but already shape-checked) values during evaluation.
        let mut live = vec![false; root + 1];
        live[root] = true;
        for i in (0..=root).rev() {
            if live[i] {
                for child in values.case(i)?.calls {
                    live[child] = true;
                }
            }
        }
        let mut built: Vec<Option<(Id, Id)>> = vec![None; root + 1];
        for (i, needed) in live.into_iter().enumerate() {
            if !needed {
                continue;
            }
            let case = values.case(i)?;
            let mut value = b.var(ctor + case.tag)?;
            let mut result = b.var(motive + 1 + case.tag)?;
            for arg in case.arguments {
                let id = match *arg {
                    Argument::Local(j) => b.var(local + j)?,
                    Argument::Child(j) => built[j].ok_or(Error::Malformed)?.0,
                };
                value = b.arena.push(Expr::App(value, id))?;
                result = b.arena.push(Expr::App(result, id))?;
            }
            for child in case.calls {
                let ih = built[child].ok_or(Error::Malformed)?.1;
                result = b.arena.push(Expr::App(result, ih))?;
            }
            built[i] = Some((value, result));
        }
        let (scrutinee, mut value) = built[root].ok_or(Error::Malformed)?;
        let mut ty = b.apply(motive, scrutinee)?;
        for domain in b.domains.into_iter().rev() {
            ty = b.arena.push(Expr::Pi(domain, ty))?;
            value = b.arena.push(Expr::Lam(domain, value))?;
        }
        b.arena.check_closed(ty, value)?;
        Ok((b.arena, crate::shared_ir::Definition { ty, value }))
    }
}
