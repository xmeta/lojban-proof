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
    })
}
