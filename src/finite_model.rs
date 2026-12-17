//! Finite first-order countermodels for closed shared-IR goals (#47, phase 2).
//!
//! Supported fragment: a prefix of model parameters (finite nonempty domains
//! `Sort 1`, elements, unary or binary relations into `Prop`, and
//! propositions), followed by a body built from implication, universal
//! quantification over elements, propositions and relations of those
//! domains, proposition variables and relation atoms. Interpretation is
//! standard and classical: `Prop` is {false, true} and each domain is a
//! finite nonempty set. A goal false in such a model is not derivable in a
//! sound kernel. No countermodel within a bound is never a proof.
//!
//! Search only enumerates candidates in a fixed order; every candidate it
//! reports has been accepted by [`verify`], which evaluates the caller's
//! expected goal directly and trusts nothing from the search.
use crate::dependent::{self, Declaration, Expr, Id};

/// Largest domain size. Binary relations then fit in 64 cells.
pub const MAX_SIZE: u8 = 8;
const MAX_PARAMS: usize = 64;
const MAX_NODES: usize = 4096;
const MAX_DEPTH: usize = 64;
const MAX_WORK: usize = 2_000_000;
const MAGIC: &[u8; 8] = b"LPFOM001";
/// Header, goal arena records and at most 64 nine-byte parameter values.
pub const MAX_ARTIFACT_BYTES: usize = 20 + MAX_NODES * 9 + MAX_PARAMS * 9;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    /// The expected goal is malformed or not a closed proposition.
    InvalidGoal,
    /// The submitted model does not fit the goal's parameters.
    InvalidModel,
    /// The goal uses a construct without a finite interpretation here.
    Unsupported,
    Limit,
}
type Result<T> = std::result::Result<T, Error>;

/// One model parameter, in binder order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    /// A domain with this many elements (1..=MAX_SIZE).
    Domain(u8),
    /// An element index of its declared domain.
    Element(u8),
    /// Relation cells, bit `x * |B| + y` (unary: bit `x`).
    Relation(u64),
    Truth(bool),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Search {
    RefutedWithModel(Vec<Value>),
    NoCountermodelWithinBound,
    Limit,
}

#[derive(Clone, Copy)]
enum Slot {
    Domain(u8),
    Element(u8),
    // Arity, domain sizes (second is 1 for unary), cells.
    Relation(u8, [u8; 2], u64),
    Truth(bool),
    Proof,
}

/// What a binder's domain ranges over in the current context.
enum Kind {
    Domain,
    Elements(u8),
    Relations(u8, [u8; 2]),
    Truths,
    Proposition,
}

struct Eval<'a> {
    nodes: &'a [Expr],
    ctx: Vec<Slot>,
    fuel: usize,
}

impl Eval<'_> {
    fn tick(&mut self, depth: usize) -> Result<()> {
        if depth >= MAX_DEPTH || self.fuel == 0 {
            return Err(Error::Limit);
        }
        self.fuel -= 1;
        Ok(())
    }
    fn node(&self, id: Id) -> Result<Expr> {
        self.nodes.get(id).copied().ok_or(Error::InvalidGoal)
    }
    /// The slot `index` binders above, where `skip` anonymous binders
    /// (inside a relation type) are not in the context.
    fn slot(&self, index: usize, skip: usize) -> Result<Slot> {
        let i = index.checked_sub(skip).ok_or(Error::Unsupported)?;
        let pos = self
            .ctx
            .len()
            .checked_sub(i + 1)
            .ok_or(Error::InvalidGoal)?;
        Ok(self.ctx[pos])
    }
    fn domain_size(&self, id: Id, skip: usize) -> Result<u8> {
        match self.node(id)? {
            Expr::Var(i) => match self.slot(i, skip)? {
                Slot::Domain(n) => Ok(n),
                _ => Err(Error::Unsupported),
            },
            _ => Err(Error::Unsupported),
        }
    }
    fn kind(&self, id: Id) -> Result<Kind> {
        match self.node(id)? {
            Expr::Sort(0) => Ok(Kind::Truths),
            Expr::Sort(1) => Ok(Kind::Domain),
            Expr::Sort(_) => Err(Error::Unsupported),
            Expr::Var(i) => match self.slot(i, 0)? {
                Slot::Domain(n) => Ok(Kind::Elements(n)),
                Slot::Truth(_) => Ok(Kind::Proposition),
                _ => Err(Error::Unsupported),
            },
            Expr::Pi(a, b) => {
                // A relation type is literally D -> Prop or D -> E -> Prop.
                let relation = match self.node(b)? {
                    Expr::Sort(0) => Some((1, [self.domain_size(a, 0)?, 1])),
                    Expr::Pi(c, d) if self.node(d)? == Expr::Sort(0) => {
                        Some((2, [self.domain_size(a, 0)?, self.domain_size(c, 1)?]))
                    }
                    _ => None,
                };
                Ok(match relation {
                    Some((arity, dims)) => Kind::Relations(arity, dims),
                    None => Kind::Proposition,
                })
            }
            Expr::App(_, _) => Ok(Kind::Proposition),
            Expr::Lam(_, _)
            | Expr::Global(_)
            | Expr::Eq(..)
            | Expr::Refl(_)
            | Expr::Transport(..) => Err(Error::Unsupported),
        }
    }
    fn element(&self, id: Id) -> Result<u8> {
        match self.node(id)? {
            Expr::Var(i) => match self.slot(i, 0)? {
                Slot::Element(e) => Ok(e),
                _ => Err(Error::Unsupported),
            },
            _ => Err(Error::Unsupported),
        }
    }
    fn truth(&mut self, id: Id, depth: usize) -> Result<bool> {
        self.tick(depth)?;
        match self.node(id)? {
            Expr::Var(i) => match self.slot(i, 0)? {
                Slot::Truth(t) => Ok(t),
                _ => Err(Error::Unsupported),
            },
            Expr::App(f, x) => {
                let (head, args) = match self.node(f)? {
                    Expr::App(g, y) => (g, vec![self.element(y)?, self.element(x)?]),
                    _ => (f, vec![self.element(x)?]),
                };
                let Expr::Var(i) = self.node(head)? else {
                    return Err(Error::Unsupported);
                };
                match self.slot(i, 0)? {
                    Slot::Relation(arity, dims, cells) if usize::from(arity) == args.len() => {
                        let y = args.get(1).copied().unwrap_or(0);
                        if args[0] >= dims[0] || y >= dims[1] {
                            return Err(Error::InvalidModel);
                        }
                        Ok(
                            cells >> (u32::from(args[0]) * u32::from(dims[1]) + u32::from(y)) & 1
                                == 1,
                        )
                    }
                    _ => Err(Error::Unsupported),
                }
            }
            Expr::Pi(a, b) => {
                // Enumerate lazily; a relation range can be large.
                let (count, slot): (u64, Box<dyn Fn(u64) -> Slot>) = match self.kind(a)? {
                    Kind::Proposition => {
                        if !self.truth(a, depth + 1)? {
                            return Ok(true);
                        }
                        (1, Box::new(|_| Slot::Proof))
                    }
                    Kind::Truths => (2, Box::new(|i| Slot::Truth(i == 1))),
                    Kind::Elements(n) => (u64::from(n), Box::new(|i| Slot::Element(i as u8))),
                    Kind::Relations(arity, dims) => {
                        let cells = u32::from(dims[0]) * u32::from(dims[1]);
                        let count = 1u64.checked_shl(cells).ok_or(Error::Limit)?;
                        if count > self.fuel as u64 {
                            return Err(Error::Limit);
                        }
                        (count, Box::new(move |c| Slot::Relation(arity, dims, c)))
                    }
                    // Rejected earlier by check_fragment; kept fail-closed.
                    Kind::Domain => return Err(Error::Unsupported),
                };
                for i in 0..count {
                    self.ctx.push(slot(i));
                    let value = self.truth(b, depth + 1);
                    self.ctx.pop();
                    if !value? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Expr::Sort(_)
            | Expr::Lam(_, _)
            | Expr::Global(_)
            | Expr::Eq(..)
            | Expr::Refl(_)
            | Expr::Transport(..) => Err(Error::Unsupported),
        }
    }
}

/// Check that `root` is a closed proposition. Rejects non-propositions.
fn check_goal(nodes: &[Expr], root: Id) -> Result<()> {
    if nodes.len() > MAX_NODES || root >= nodes.len() {
        return Err(Error::InvalidGoal);
    }
    match dependent::check_declarations(nodes, &[Declaration::Postulate { ty: root }]) {
        Ok(levels) if levels == [0] => Ok(()),
        Err(dependent::Error::Limit) => Err(Error::Limit),
        _ => Err(Error::InvalidGoal),
    }
}

/// Value-independent shape of a context entry, for fragment validation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Domain,
    Element,
    Relation(usize),
    Truth,
    Proof,
}

enum ShapeKind {
    Domain,
    Elements,
    Relations(usize),
    Truths,
    Proposition,
}

/// Check, before any evaluation, that every reachable node of the prefix and
/// body is in the supported fragment. Evaluation short-circuits, so without
/// this an unsupported subterm in an unvisited branch could go unnoticed.
fn check_fragment(nodes: &[Expr], root: Id, params: usize) -> Result<()> {
    struct V<'a> {
        nodes: &'a [Expr],
        ctx: Vec<Shape>,
        work: usize,
    }
    impl V<'_> {
        fn node(&mut self, id: Id, depth: usize) -> Result<Expr> {
            if depth >= MAX_DEPTH {
                return Err(Error::Limit);
            }
            self.work = self.work.checked_sub(1).ok_or(Error::Limit)?;
            self.nodes.get(id).copied().ok_or(Error::InvalidGoal)
        }
        fn slot(&self, index: usize, skip: usize) -> Result<Shape> {
            let i = index.checked_sub(skip).ok_or(Error::Unsupported)?;
            let pos = self
                .ctx
                .len()
                .checked_sub(i + 1)
                .ok_or(Error::InvalidGoal)?;
            Ok(self.ctx[pos])
        }
        fn domain(&mut self, id: Id, skip: usize, depth: usize) -> Result<()> {
            match self.node(id, depth)? {
                Expr::Var(i) if self.slot(i, skip)? == Shape::Domain => Ok(()),
                _ => Err(Error::Unsupported),
            }
        }
        fn kind(&mut self, id: Id, depth: usize) -> Result<ShapeKind> {
            Ok(match self.node(id, depth)? {
                Expr::Sort(0) => ShapeKind::Truths,
                Expr::Sort(1) => ShapeKind::Domain,
                Expr::Var(i) => match self.slot(i, 0)? {
                    Shape::Domain => ShapeKind::Elements,
                    Shape::Truth => ShapeKind::Proposition,
                    _ => return Err(Error::Unsupported),
                },
                Expr::Pi(a, b) => match self.node(b, depth + 1)? {
                    Expr::Sort(0) => {
                        self.domain(a, 0, depth + 1)?;
                        ShapeKind::Relations(1)
                    }
                    Expr::Pi(c, d) if self.node(d, depth + 2)? == Expr::Sort(0) => {
                        self.domain(a, 0, depth + 1)?;
                        self.domain(c, 1, depth + 2)?;
                        ShapeKind::Relations(2)
                    }
                    _ => ShapeKind::Proposition,
                },
                Expr::App(_, _) => ShapeKind::Proposition,
                Expr::Sort(_)
                | Expr::Lam(_, _)
                | Expr::Global(_)
                | Expr::Eq(..)
                | Expr::Refl(_)
                | Expr::Transport(..) => return Err(Error::Unsupported),
            })
        }
        fn element(&mut self, id: Id, depth: usize) -> Result<()> {
            match self.node(id, depth)? {
                Expr::Var(i) if self.slot(i, 0)? == Shape::Element => Ok(()),
                _ => Err(Error::Unsupported),
            }
        }
        fn proposition(&mut self, id: Id, depth: usize) -> Result<()> {
            match self.node(id, depth)? {
                Expr::Var(i) if self.slot(i, 0)? == Shape::Truth => Ok(()),
                Expr::App(f, x) => {
                    self.element(x, depth + 1)?;
                    let (head, arity) = match self.node(f, depth + 1)? {
                        Expr::App(g, y) => {
                            self.element(y, depth + 2)?;
                            (g, 2)
                        }
                        _ => (f, 1),
                    };
                    match self.node(head, depth + 1)? {
                        Expr::Var(i) if self.slot(i, 0)? == Shape::Relation(arity) => Ok(()),
                        _ => Err(Error::Unsupported),
                    }
                }
                Expr::Pi(a, b) => {
                    let shape = match self.kind(a, depth + 1)? {
                        ShapeKind::Proposition => {
                            self.proposition(a, depth + 1)?;
                            Shape::Proof
                        }
                        ShapeKind::Truths => Shape::Truth,
                        ShapeKind::Elements => Shape::Element,
                        ShapeKind::Relations(k) => Shape::Relation(k),
                        ShapeKind::Domain => return Err(Error::Unsupported),
                    };
                    self.ctx.push(shape);
                    let body = self.proposition(b, depth + 1);
                    self.ctx.pop();
                    body
                }
                _ => Err(Error::Unsupported),
            }
        }
    }
    let mut v = V {
        nodes,
        ctx: Vec::new(),
        work: MAX_WORK,
    };
    let mut body = root;
    for _ in 0..params {
        let Expr::Pi(a, b) = v.node(body, 0)? else {
            return Err(Error::InvalidModel);
        };
        let shape = match v.kind(a, 0)? {
            ShapeKind::Domain => Shape::Domain,
            ShapeKind::Elements => Shape::Element,
            ShapeKind::Relations(k) => Shape::Relation(k),
            ShapeKind::Truths => Shape::Truth,
            ShapeKind::Proposition => return Err(Error::Unsupported),
        };
        v.ctx.push(shape);
        body = b;
    }
    v.proposition(body, 0)
}

/// Bind the parameter prefix to `model`, returning the body.
fn bind(e: &mut Eval, root: Id, model: &[Value]) -> Result<Id> {
    let mut body = root;
    for value in model {
        let Expr::Pi(a, b) = e.node(body)? else {
            return Err(Error::InvalidModel);
        };
        let slot = match (e.kind(a)?, *value) {
            (Kind::Domain, Value::Domain(n)) if (1..=MAX_SIZE).contains(&n) => Slot::Domain(n),
            (Kind::Elements(n), Value::Element(x)) if x < n => Slot::Element(x),
            (Kind::Relations(arity, dims), Value::Relation(c)) => {
                let cells = u32::from(dims[0]) * u32::from(dims[1]);
                if cells < 64 && c >> cells != 0 {
                    return Err(Error::InvalidModel);
                }
                Slot::Relation(arity, dims, c)
            }
            (Kind::Truths, Value::Truth(t)) => Slot::Truth(t),
            (Kind::Proposition, _) => return Err(Error::Unsupported),
            _ => return Err(Error::InvalidModel),
        };
        e.ctx.push(slot);
        body = b;
    }
    Ok(body)
}

/// Independently evaluate `model` against the caller's expected goal.
/// `Ok(true)` means the goal is false in the model: a checked countermodel.
pub fn verify(nodes: &[Expr], root: Id, model: &[Value]) -> Result<bool> {
    if model.len() > MAX_PARAMS {
        return Err(Error::Limit);
    }
    check_goal(nodes, root)?;
    check_fragment(nodes, root, model.len())?;
    let mut fuel = MAX_WORK;
    evaluate(nodes, root, model, &mut fuel)
}

/// Evaluate a model against an already checked goal, sharing `fuel`.
fn evaluate(nodes: &[Expr], root: Id, model: &[Value], fuel: &mut usize) -> Result<bool> {
    let mut e = Eval {
        nodes,
        ctx: Vec::new(),
        fuel: *fuel,
    };
    let body = bind(&mut e, root, model)?;
    let value = e.truth(body, 0);
    *fuel = e.fuel;
    Ok(!value?)
}

/// Enumerate models for the first `params` binders: domain sizes 1..=`max`
/// and then every value of each later parameter, in binder order with
/// smaller values first. Unused parameters take only their smallest value.
/// The first candidate that [`verify`] accepts wins.
pub fn find(nodes: &[Expr], root: Id, params: usize, max: u8) -> Result<Search> {
    if params > MAX_PARAMS || !(1..=MAX_SIZE).contains(&max) {
        return Err(Error::Limit);
    }
    check_goal(nodes, root)?;
    check_fragment(nodes, root, params)?;
    let mut work = MAX_WORK;
    let used = used_parameters(nodes, root, params, &mut work)?;
    let mut model = Vec::with_capacity(params);
    match enumerate(nodes, root, &used, max, &mut model, &mut work) {
        // Re-evaluate from scratch with a fresh budget before reporting.
        Ok(true) => match verify(nodes, root, &model) {
            Ok(true) => Ok(Search::RefutedWithModel(model)),
            Err(Error::Limit) => Ok(Search::Limit),
            _ => Err(Error::InvalidModel),
        },
        Ok(false) => Ok(Search::NoCountermodelWithinBound),
        Err(Error::Limit) => Ok(Search::Limit),
        Err(e) => Err(e),
    }
}

/// Whether `Var(k)` (counted at `id`) occurs in the expression.
fn occurs(nodes: &[Expr], id: Id, k: usize, depth: usize, work: &mut usize) -> Result<bool> {
    if depth >= MAX_DEPTH {
        return Err(Error::Limit);
    }
    *work = work.checked_sub(1).ok_or(Error::Limit)?;
    Ok(match *nodes.get(id).ok_or(Error::InvalidGoal)? {
        Expr::Var(i) => i == k,
        Expr::Sort(_) | Expr::Global(_) => false,
        Expr::Eq(..) | Expr::Refl(_) | Expr::Transport(..) => return Err(Error::Unsupported),
        Expr::App(a, b) => {
            occurs(nodes, a, k, depth + 1, work)? || occurs(nodes, b, k, depth + 1, work)?
        }
        Expr::Pi(a, b) | Expr::Lam(a, b) => {
            occurs(nodes, a, k, depth + 1, work)? || occurs(nodes, b, k + 1, depth + 1, work)?
        }
    })
}

/// A parameter is used if the body, or the type of a later used parameter,
/// refers to it. An unused parameter cannot affect the goal's value, so
/// search fixes it to its smallest value instead of enumerating it.
fn used_parameters(nodes: &[Expr], root: Id, params: usize, work: &mut usize) -> Result<Vec<bool>> {
    let mut domains = Vec::with_capacity(params);
    let mut body = root;
    for _ in 0..params {
        match *nodes.get(body).ok_or(Error::InvalidGoal)? {
            Expr::Pi(a, b) => {
                domains.push(a);
                body = b;
            }
            _ => return Err(Error::InvalidModel),
        }
    }
    let mut used = vec![false; params];
    for i in (0..params).rev() {
        used[i] = occurs(nodes, body, params - 1 - i, 0, work)?;
        for j in i + 1..params {
            if !used[i] && used[j] {
                used[i] = occurs(nodes, domains[j], j - 1 - i, 0, work)?;
            }
        }
    }
    Ok(used)
}

fn enumerate(
    nodes: &[Expr],
    root: Id,
    used: &[bool],
    max: u8,
    model: &mut Vec<Value>,
    work: &mut usize,
) -> Result<bool> {
    let params = used.len();
    if model.len() == params {
        *work = work.checked_sub(1).ok_or(Error::Limit)?;
        return evaluate(nodes, root, model, work);
    }
    // Rebuild the context for the bound prefix to learn the next kind.
    let mut e = Eval {
        nodes,
        ctx: Vec::new(),
        fuel: *work,
    };
    let at = bind(&mut e, root, model)?;
    let Expr::Pi(a, _) = e.node(at)? else {
        return Err(Error::InvalidGoal);
    };
    let all = used[model.len()];
    // Unused parameters take only their smallest value. Candidates are
    // produced lazily so a large relation range allocates nothing.
    let (count, value): (u64, Box<dyn Fn(u64) -> Value>) = match e.kind(a)? {
        Kind::Domain => (u64::from(max), Box::new(|i| Value::Domain(i as u8 + 1))),
        Kind::Elements(n) => (u64::from(n), Box::new(|i| Value::Element(i as u8))),
        Kind::Truths => (2, Box::new(|i| Value::Truth(i == 1))),
        Kind::Relations(_, dims) => {
            let cells = u32::from(dims[0]) * u32::from(dims[1]);
            // 64 cells has 2^64 values; only an unused relation is fine.
            let count = match 1u64.checked_shl(cells) {
                _ if !all => 1,
                Some(count) if count <= *work as u64 => count,
                _ => return Err(Error::Limit),
            };
            (count, Box::new(Value::Relation))
        }
        Kind::Proposition => return Err(Error::Unsupported),
    };
    for i in 0..if all { count } else { 1 } {
        model.push(value(i));
        if enumerate(nodes, root, used, max, model, work)? {
            return Ok(true);
        }
        model.pop();
    }
    Ok(false)
}

fn put(out: &mut Vec<u8>, tag: u8, a: u32, b: u32) {
    out.push(tag);
    out.extend(a.to_le_bytes());
    out.extend(b.to_le_bytes());
}

/// Canonical bytes of the expected goal: node count, root, then records.
fn goal_prefix(nodes: &[Expr], root: Id) -> Result<Vec<u8>> {
    if nodes.len() > MAX_NODES || root >= nodes.len() {
        return Err(Error::Limit);
    }
    let mut out = MAGIC.to_vec();
    let count = u32::try_from(nodes.len()).map_err(|_| Error::Limit)?;
    out.extend(count.to_le_bytes());
    out.extend((root as u32).to_le_bytes());
    for node in nodes {
        let field = |x: usize| u32::try_from(x).map_err(|_| Error::InvalidGoal);
        match *node {
            Expr::Sort(l) => put(&mut out, 0, l, 0),
            Expr::Var(i) => put(&mut out, 1, field(i)?, 0),
            Expr::Pi(a, b) => put(&mut out, 3, field(a)?, field(b)?),
            Expr::App(a, b) => put(&mut out, 5, field(a)?, field(b)?),
            Expr::Global(_)
            | Expr::Lam(_, _)
            | Expr::Eq(..)
            | Expr::Refl(_)
            | Expr::Transport(..) => return Err(Error::Unsupported),
        }
    }
    Ok(out)
}

/// LPFOM001: magic, u32 node count, u32 root, goal node records (tag byte
/// and two u32), u32 parameter count, then per parameter a tag byte and
/// a u64 value. All little-endian. Only a checked countermodel is encoded.
pub fn encode_artifact(nodes: &[Expr], root: Id, model: &[Value]) -> Result<Vec<u8>> {
    if !verify(nodes, root, model)? {
        return Err(Error::InvalidModel);
    }
    let mut out = goal_prefix(nodes, root)?;
    out.extend((model.len() as u32).to_le_bytes());
    for value in model {
        let (tag, v) = match *value {
            Value::Domain(n) => (0, u64::from(n)),
            Value::Element(x) => (1, u64::from(x)),
            Value::Relation(c) => (2, c),
            Value::Truth(t) => (3, u64::from(t)),
        };
        out.push(tag);
        out.extend(v.to_le_bytes());
    }
    Ok(out)
}

/// Recheck an artifact against an independently supplied expected goal.
/// The goal bytes must match exactly; the model is then evaluated.
pub fn verify_artifact(nodes: &[Expr], root: Id, bytes: &[u8]) -> Result<Vec<Value>> {
    if bytes.len() > MAX_ARTIFACT_BYTES {
        return Err(Error::Limit);
    }
    let prefix = goal_prefix(nodes, root)?;
    let rest = bytes
        .strip_prefix(prefix.as_slice())
        .ok_or(Error::InvalidModel)?;
    let (count, mut rest) = rest.split_first_chunk::<4>().ok_or(Error::InvalidModel)?;
    let count = u32::from_le_bytes(*count) as usize;
    if count > MAX_PARAMS {
        return Err(Error::Limit);
    }
    if rest.len() != count * 9 {
        return Err(Error::InvalidModel);
    }
    let mut model = Vec::with_capacity(count);
    while let Some((&tag, tail)) = rest.split_first() {
        let (v, tail) = tail.split_first_chunk::<8>().ok_or(Error::InvalidModel)?;
        let v = u64::from_le_bytes(*v);
        let small = || u8::try_from(v).map_err(|_| Error::InvalidModel);
        model.push(match tag {
            0 => Value::Domain(small()?),
            1 => Value::Element(small()?),
            2 => Value::Relation(v),
            3 if v <= 1 => Value::Truth(v == 1),
            _ => return Err(Error::InvalidModel),
        });
        rest = tail;
    }
    if !verify(nodes, root, &model)? {
        return Err(Error::InvalidModel);
    }
    Ok(model)
}
