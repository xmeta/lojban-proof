//! Explicit per-declaration universe instantiation.
//!
//! A bounded specialization pass translates each declaration to the shared
//! symbolic universe checker. It does not trust previously checked instances.
use crate::{
    dependent::{Definition, Error, MAX_INPUT},
    universe::{self, Expr as E, Level, LevelId, SortClass, MAX_LEVELS, MAX_PARAMS},
};
use std::collections::BTreeMap;
use Error::*;

pub const MAX_DECLARATIONS: usize = 64;
pub const MAX_INSTANCES: usize = 256;
pub const MAX_INSTANCE_DEPTH: usize = 32;
const MAX_EXPANSION_WORK: usize = 65_536;
pub type Id = usize;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Sort(LevelId),
    Var(usize),
    /// Prior declaration ordinal and exactly its ordered universe arguments.
    Global(usize, Vec<LevelId>),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
    Eq(Id, Id),
    Refl(Id),
    Transport(Id, Id, Id),
}

#[derive(Clone, Debug)]
pub struct Declaration {
    pub params: usize,
    pub levels: Vec<Level>,
    pub nodes: Vec<Expr>,
    pub definition: Definition,
}

/// Check each declaration universally in its own universe scope. All
/// declarations, including unused ones, must pass; no postulates are accepted.
/// The result is ordered by declaration, not by specialized instance.
pub fn check(program: &[Declaration]) -> Result<Vec<SortClass>, Error> {
    if program.len() > MAX_DECLARATIONS {
        return Err(Limit);
    }
    let mut nodes = 0usize;
    let mut levels = 0usize;
    for d in program {
        if d.params > MAX_PARAMS {
            return Err(Limit);
        }
        nodes = nodes.checked_add(d.nodes.len()).ok_or(Limit)?;
        levels = levels.checked_add(d.levels.len()).ok_or(Limit)?;
        if nodes > MAX_INPUT || levels > MAX_LEVELS {
            return Err(Limit);
        }
        // Bound even unused global argument lists before copying any input.
        for n in &d.nodes {
            if let Expr::Global(_, args) = n {
                if args.len() > MAX_PARAMS {
                    return Err(Limit);
                }
            }
        }
    }
    let mut result = Vec::with_capacity(program.len());
    for (i, d) in program.iter().enumerate() {
        let mut s = Specializer {
            program,
            levels: vec![],
            level_ids: BTreeMap::new(),
            nodes: vec![],
            defs: vec![],
            instances: BTreeMap::new(),
            work: MAX_EXPANSION_WORK,
        };
        let args = (0..d.params)
            .map(|p| s.level(Level::Param(p)))
            .collect::<Result<Vec<_>, _>>()?;
        let root = s.instance(i, &args, 0)?;
        let classes = universe::check(d.params, &s.levels, &s.nodes, &s.defs)?;
        result.push(*classes.get(root).ok_or(Malformed)?);
    }
    Ok(result)
}

struct Specializer<'a> {
    program: &'a [Declaration],
    levels: Vec<Level>,
    level_ids: BTreeMap<Level, LevelId>,
    nodes: Vec<E>,
    defs: Vec<Definition>,
    instances: BTreeMap<(usize, Vec<LevelId>), usize>,
    work: usize,
}
impl Specializer<'_> {
    fn step(&mut self) -> Result<(), Error> {
        self.work = self.work.checked_sub(1).ok_or(Limit)?;
        Ok(())
    }
    fn level(&mut self, level: Level) -> Result<LevelId, Error> {
        self.step()?;
        if let Some(&id) = self.level_ids.get(&level) {
            return Ok(id);
        }
        if self.levels.len() >= MAX_LEVELS {
            return Err(Limit);
        }
        let id = self.levels.len();
        self.levels.push(level);
        self.level_ids.insert(level, id);
        Ok(id)
    }
    fn node(&mut self, node: E) -> Result<Id, Error> {
        self.step()?;
        if self.nodes.len() >= MAX_INPUT {
            return Err(Limit);
        }
        let id = self.nodes.len();
        self.nodes.push(node);
        Ok(id)
    }
    fn instance(&mut self, ordinal: usize, args: &[LevelId], depth: usize) -> Result<usize, Error> {
        self.step()?;
        if depth >= MAX_INSTANCE_DEPTH {
            return Err(Limit);
        }
        let d = self.program.get(ordinal).ok_or(Unbound)?;
        if args.len() != d.params {
            return Err(Malformed);
        }
        let key = (ordinal, args.to_vec());
        if let Some(&id) = self.instances.get(&key) {
            return Ok(id);
        }
        // Strictly decreasing declaration ordinals prevent recursive instances.
        let mut levels = Vec::with_capacity(d.levels.len());
        for &l in &d.levels {
            self.step()?;
            let at = |i: usize| levels.get(i).copied().ok_or(Malformed);
            let id = match l {
                Level::Zero => self.level(Level::Zero)?,
                Level::Param(p) => *args.get(p).ok_or(Unbound)?,
                Level::Succ(a) => self.level(Level::Succ(at(a)?))?,
                Level::Max(a, b) => self.level(Level::Max(at(a)?, at(b)?))?,
                Level::IMax(a, b) => self.level(Level::IMax(at(a)?, at(b)?))?,
            };
            levels.push(id);
        }
        let mut nodes = Vec::with_capacity(d.nodes.len());
        for n in &d.nodes {
            self.step()?;
            let at = |i: usize| nodes.get(i).copied().ok_or(Malformed);
            let lowered = match n {
                Expr::Sort(u) => E::Sort(*levels.get(*u).ok_or(Malformed)?),
                Expr::Var(i) => E::Var(*i),
                Expr::Global(g, us) => {
                    if *g >= ordinal {
                        return Err(Unbound);
                    }
                    let mapped = us
                        .iter()
                        .map(|u| levels.get(*u).copied().ok_or(Malformed))
                        .collect::<Result<Vec<_>, _>>()?;
                    E::Global(self.instance(*g, &mapped, depth + 1)?)
                }
                Expr::Pi(a, b) => E::Pi(at(*a)?, at(*b)?),
                Expr::Lam(a, b) => E::Lam(at(*a)?, at(*b)?),
                Expr::App(a, b) => E::App(at(*a)?, at(*b)?),
                Expr::Eq(a, b) => E::Eq(at(*a)?, at(*b)?),
                Expr::Refl(a) => E::Refl(at(*a)?),
                Expr::Transport(m, b, p) => E::Transport(at(*m)?, at(*b)?, at(*p)?),
            };
            nodes.push(self.node(lowered)?);
        }
        let at = |i: usize| nodes.get(i).copied().ok_or(Malformed);
        let definition = Definition {
            ty: at(d.definition.ty)?,
            value: at(d.definition.value)?,
        };
        if self.defs.len() >= MAX_INSTANCES {
            return Err(Limit);
        }
        let id = self.defs.len();
        self.defs.push(definition);
        self.instances.insert(key, id);
        Ok(id)
    }
}
