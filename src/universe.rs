//! Bounded symbolic universe levels for an explicitly separate checker API.
//! No symbolic values are serialized in existing concrete certificates.
use crate::dependent::{self, Definition, Error};
use Error::*;

pub const MAX_PARAMS: usize = 6;
pub const MAX_LEVELS: usize = 4096;
const STORAGE: usize = 8192;
pub type LevelId = usize;
pub type Id = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    Zero,
    Param(usize),
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expr {
    Sort(LevelId),
    Var(usize),
    Global(usize),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
    Eq(Id, Id),
    Refl(Id),
    Transport(Id, Id, Id),
}

/// Classification under every assignment of the shared universe parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SortClass {
    AlwaysProp,
    AlwaysType,
    Varies,
}

// For a fixed zero/nonzero mask, a level is max(c, p_i + offset_i)
// over positive parameters. Zero parameters are replaced by 0. A
// canonical constant is zero if dominated by any positive term at
// its smallest value (p_i=1). Each remaining offset is indispensable
// because that parameter may independently grow without bound.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Piece {
    constant: u32,
    offsets: [Option<u32>; MAX_PARAMS],
}
impl Piece {
    fn zero() -> Self {
        Self {
            constant: 0,
            offsets: [None; MAX_PARAMS],
        }
    }
    fn is_zero(&self) -> bool {
        self.constant == 0 && self.offsets.iter().all(Option::is_none)
    }
    fn canonicalize(&mut self) {
        if self
            .offsets
            .iter()
            .flatten()
            .any(|&k| u64::from(k) + 1 >= u64::from(self.constant))
        {
            self.constant = 0;
        }
    }
    fn succ(&self) -> Result<Self, Error> {
        let mut p = self.clone();
        p.constant = p.constant.checked_add(1).ok_or(Limit)?;
        for k in p.offsets.iter_mut().flatten() {
            *k = k.checked_add(1).ok_or(Limit)?;
        }
        p.canonicalize();
        Ok(p)
    }
    fn max(&self, other: &Self) -> Self {
        let mut p = self.clone();
        p.constant = p.constant.max(other.constant);
        for (a, b) in p.offsets.iter_mut().zip(other.offsets) {
            *a = (*a).max(b);
        }
        p.canonicalize();
        p
    }
}

// All stored IDs are private to the invocation. Sort(0) in the internal
// symbolic kernel means the zero normal form, not input level index 0.
pub(crate) struct Context {
    forms: Vec<Vec<Piece>>,
}
impl Context {
    fn new(params: usize) -> Result<Self, Error> {
        if params > MAX_PARAMS {
            return Err(Limit);
        }
        Ok(Self {
            forms: vec![vec![Piece::zero(); 1 << params]],
        })
    }
    fn push(&mut self, form: Vec<Piece>) -> Result<u32, Error> {
        if self.forms.len() >= STORAGE {
            return Err(Limit);
        }
        let id = self.forms.len() as u32;
        self.forms.push(form);
        Ok(id)
    }
    pub(crate) fn succ(&mut self, id: u32) -> Result<u32, Error> {
        let next = self.forms[id as usize]
            .iter()
            .map(Piece::succ)
            .collect::<Result<Vec<_>, _>>()?;
        self.push(next)
    }
    fn combine(&mut self, a: u32, b: u32, imax: bool) -> Result<u32, Error> {
        let next = self.forms[a as usize]
            .iter()
            .zip(&self.forms[b as usize])
            .map(|(a, b)| {
                if imax && b.is_zero() {
                    Piece::zero()
                } else {
                    a.max(b)
                }
            })
            .collect();
        self.push(next)
    }
    pub(crate) fn imax(&mut self, a: u32, b: u32) -> Result<u32, Error> {
        self.combine(a, b, true)
    }
    pub(crate) fn equal(&self, a: u32, b: u32) -> bool {
        self.forms[a as usize] == self.forms[b as usize]
    }
    pub(crate) fn classify(&self, id: u32) -> SortClass {
        let form = &self.forms[id as usize];
        if form.iter().all(Piece::is_zero) {
            SortClass::AlwaysProp
        } else if form.iter().all(|p| !p.is_zero()) {
            SortClass::AlwaysType
        } else {
            SortClass::Varies
        }
    }
    fn from_levels(params: usize, levels: &[Level]) -> Result<(Self, Vec<u32>), Error> {
        if levels.len() > MAX_LEVELS {
            return Err(Limit);
        }
        let mut ctx = Self::new(params)?;
        let mut ids = Vec::with_capacity(levels.len());
        for &level in levels {
            let lookup = |i: usize| ids.get(i).copied().ok_or(Malformed);
            let id = match level {
                Level::Zero => 0,
                Level::Param(p) => {
                    if p >= params {
                        return Err(Unbound);
                    }
                    let form = (0..1usize << params)
                        .map(|mask| {
                            let mut piece = Piece::zero();
                            if mask & (1 << p) != 0 {
                                piece.offsets[p] = Some(0);
                            }
                            piece
                        })
                        .collect();
                    ctx.push(form)?
                }
                Level::Succ(a) => ctx.succ(lookup(a)?)?,
                Level::Max(a, b) => ctx.combine(lookup(a)?, lookup(b)?, false)?,
                Level::IMax(a, b) => ctx.imax(lookup(a)?, lookup(b)?)?,
            };
            ids.push(id);
        }
        Ok((ctx, ids))
    }
}

/// Semantic equality for all nonnegative assignments (not finite sampling).
/// Invalid nodes, including unused nodes, are rejected before comparison.
pub fn equivalent(params: usize, levels: &[Level], a: LevelId, b: LevelId) -> Result<bool, Error> {
    let (ctx, ids) = Context::from_levels(params, levels)?;
    Ok(ctx.equal(*ids.get(a).ok_or(Malformed)?, *ids.get(b).ok_or(Malformed)?))
}

/// Check definitions uniformly under every assignment of one shared list of
/// universe parameters. Global references use that same assignment; explicit
/// per-global universe instantiation, cumulativity, certificates and postulates
/// are deliberately not part of this API. Existing concrete checker is unchanged.
pub fn check(
    params: usize,
    levels: &[Level],
    nodes: &[Expr],
    defs: &[Definition],
) -> Result<Vec<SortClass>, Error> {
    if nodes.len() > dependent::MAX_INPUT || defs.len() > dependent::MAX_INPUT {
        return Err(Limit);
    }
    let (ctx, ids) = Context::from_levels(params, levels)?;
    use dependent::Expr as E;
    let nodes = nodes
        .iter()
        .map(|&n| {
            Ok(match n {
                Expr::Sort(u) => E::Sort(*ids.get(u).ok_or(Malformed)?),
                Expr::Var(i) => E::Var(i),
                Expr::Global(i) => E::Global(i),
                Expr::Pi(a, b) => E::Pi(a, b),
                Expr::Lam(a, b) => E::Lam(a, b),
                Expr::App(a, b) => E::App(a, b),
                Expr::Eq(a, b) => E::Eq(a, b),
                Expr::Refl(a) => E::Refl(a),
                Expr::Transport(m, b, p) => E::Transport(m, b, p),
            })
        })
        .collect::<Result<Vec<_>, Error>>()?;
    dependent::check_symbolic(&nodes, defs, ctx)
}
