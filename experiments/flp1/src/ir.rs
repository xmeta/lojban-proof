//! Typed, explicit IR. User spellings never become Lean identifiers.
use crate::ast::{error, Kind, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

pub const MAX_DIGITS: usize = 64;
pub const MAX_BINDINGS: usize = 256;
pub const MAX_STATEMENTS: usize = 256;
pub const MAX_DEPTH: usize = 48;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Family {
    Alias,
    Predicate,
    Individual,
    Parameter,
    Primitive,
    Reference,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Name {
    pub family: Family,
    pub base: String,
    pub index: Option<String>,
}

impl Name {
    pub fn new(base: &str, index: Option<&str>, span: Range<usize>) -> Result<Self> {
        let family = match base {
            "broda" | "brode" | "brodi" | "brodo" | "brodu" => Family::Alias,
            "bu'a" | "bu'e" | "bu'i" => Family::Predicate,
            "da" | "de" | "di" => Family::Individual,
            "ko'a" | "ko'e" | "ko'i" | "ko'o" | "ko'u" | "fo'a" | "fo'e" | "fo'i" | "fo'o"
            | "fo'u" => Family::Parameter,
            "blanu" | "xunre" | "pelxu" | "prami" => Family::Primitive,
            "go'i" | "go'e" | "go'a" | "go'u" | "go'o" | "nei" | "no'a" => Family::Reference,
            _ => {
                return Err(error(
                    Kind::UnsupportedReference,
                    span,
                    "unsupported name or reference family",
                ))
            }
        };
        let index = if let Some(s) = index {
            if s.len() > MAX_DIGITS {
                return Err(error(Kind::Limit, span, "subscript digit limit"));
            }
            if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
                return Err(error(
                    Kind::UnsupportedReference,
                    span,
                    "only nonnegative decimal subscripts",
                ));
            }
            if family == Family::Primitive {
                return Err(error(
                    Kind::UnsupportedReference,
                    span,
                    "primitive subscripts not supported",
                ));
            }
            let n = s.trim_start_matches('0');
            Some(if n.is_empty() { "0" } else { n }.to_owned())
        } else {
            None
        };
        Ok(Self {
            family,
            base: base.to_owned(),
            index,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Domain {
    A,
    B,
}
impl Domain {
    pub fn lean(self) -> &'static str {
        match self {
            Self::A => "A",
            Self::B => "B",
        }
    }
    fn parse(s: &str) -> Option<Self> {
        match s {
            "A" => Some(Self::A),
            "B" => Some(Self::B),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Individual(Domain),
    Predicate(Vec<Domain>),
}
impl Ty {
    pub fn domains(&self) -> Vec<Domain> {
        match self {
            Self::Individual(d) => vec![*d],
            Self::Predicate(ds) => ds.clone(),
        }
    }
    pub fn lean(&self) -> String {
        match self {
            Self::Individual(d) => d.lean().to_owned(),
            Self::Predicate(ds) => ds
                .iter()
                .map(|d| d.lean())
                .chain(["Prop"])
                .collect::<Vec<_>>()
                .join(" -> "),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Environment {
    pub(crate) types: BTreeMap<Name, Ty>,
}
impl Environment {
    // Explicit metadata, not an alternative Lojban syntax. Each row specifies
    // base, decimal index (or '-'), and domain(s) A/B in place order.
    pub fn from_tsv(source: &str) -> Result<Self> {
        if source.len() > 32_768 {
            return Err(error(
                Kind::Limit,
                0..source.len(),
                "environment byte limit",
            ));
        }
        let mut env = Self::default();
        let mut start = 0;
        for line in source.split_inclusive('\n') {
            let span = start..start + line.len();
            start = span.end;
            let line = line.strip_suffix('\n').unwrap_or(line);
            if line.is_empty() {
                continue;
            }
            let fields: Vec<_> = line.split('\t').collect();
            let [base, index, ty] = fields.as_slice() else {
                return Err(error(
                    Kind::Type,
                    span,
                    "expected base, index and type TSV fields",
                ));
            };
            let name = Name::new(base, (*index != "-").then_some(*index), span.clone())?;
            let ds: Option<Vec<_>> = ty.split(',').map(Domain::parse).collect();
            let ds = ds.ok_or_else(|| {
                error(Kind::Type, span.clone(), "explicit domain A or B required")
            })?;
            let ty = match name.family {
                Family::Individual | Family::Parameter if ds.len() == 1 => Ty::Individual(ds[0]),
                Family::Predicate if (1..=2).contains(&ds.len()) => Ty::Predicate(ds),
                Family::Primitive if ds.len() == if name.base == "prami" { 2 } else { 1 } => {
                    Ty::Predicate(ds)
                }
                _ => {
                    return Err(error(
                        Kind::Type,
                        span,
                        "unsupported family, zero arity or wrong signature",
                    ))
                }
            };
            if env.types.len() >= MAX_BINDINGS {
                return Err(error(Kind::Limit, span, "environment declaration limit"));
            }
            if env.types.insert(name, ty).is_some() {
                return Err(error(
                    Kind::Duplicate,
                    span,
                    "duplicate normalized declaration",
                ));
            }
        }
        Ok(env)
    }
    pub fn parameters(&self) -> Vec<(Name, Ty)> {
        self.types
            .iter()
            .filter(|(n, _)| matches!(n.family, Family::Parameter | Family::Primitive))
            .map(|(n, t)| (n.clone(), t.clone()))
            .collect()
    }
    pub fn domains(&self) -> Vec<Domain> {
        self.types
            .values()
            .flat_map(Ty::domains)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Symbol {
    Param(usize),
    Bound(u32),
}
impl Symbol {
    pub fn lean(self) -> String {
        match self {
            Self::Param(i) => format!("p{i}"),
            Self::Bound(i) => format!("b{i}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    pub predicate: Symbol,
    pub arguments: Vec<Symbol>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quantifier {
    All,
    Exists,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    pub id: u32,
    pub ty: Ty,
}
pub type F = Arc<Formula>;
#[derive(Clone, Debug)]
pub enum Formula {
    Atom(Atom),
    Equality(Symbol, Symbol),
    Arrow(F, F),
    Quant(Quantifier, Binding, F),
}

// Collision-free identity: the full immutable source and canonical type
// environment, not a process-random or truncated hash. Each new edit is
// elaborated from scratch; there is no proof or elaboration cache.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Revision {
    pub source: String,
    pub environment: Environment,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatementId {
    pub revision: Arc<Revision>,
    pub ordinal: usize,
}
#[derive(Clone, Debug)]
pub struct ReferenceEdge {
    pub span: Range<usize>,
    pub target: StatementId,
    pub target_span: Range<usize>,
}
#[derive(Clone, Debug)]
pub struct Statement {
    pub id: StatementId,
    pub span: Range<usize>,
    pub formula: F,
    pub dependencies: Vec<StatementId>,
    pub references: Vec<ReferenceEdge>,
}
#[derive(Clone, Debug)]
pub struct Document {
    pub revision: Arc<Revision>,
    pub statements: Vec<Statement>,
}

// Bounded alpha comparison, retaining exact free-variable identity.
pub fn alpha_equal(a: &F, b: &F) -> Result<bool> {
    fn same(x: Symbol, y: Symbol, binders: &[(u32, u32)]) -> bool {
        match (x, y) {
            (Symbol::Bound(i), Symbol::Bound(j)) => {
                let l = binders.iter().rposition(|(x, _)| *x == i);
                let r = binders.iter().rposition(|(_, y)| *y == j);
                match (l, r) {
                    (None, None) => i == j,
                    (Some(l), Some(r)) => l == r,
                    _ => false,
                }
            }
            _ => x == y,
        }
    }
    fn go(
        a: &F,
        b: &F,
        binders: &mut Vec<(u32, u32)>,
        depth: usize,
        fuel: &mut usize,
    ) -> Result<bool> {
        if depth >= MAX_DEPTH || *fuel == 0 {
            return Err(error(Kind::Limit, 0..0, "alpha comparison limit"));
        }
        *fuel -= 1;
        Ok(match (a.as_ref(), b.as_ref()) {
            (Formula::Atom(x), Formula::Atom(y)) => {
                same(x.predicate, y.predicate, binders)
                    && x.arguments.len() == y.arguments.len()
                    && x.arguments
                        .iter()
                        .zip(&y.arguments)
                        .all(|(&x, &y)| same(x, y, binders))
            }
            (Formula::Equality(a, b), Formula::Equality(c, d)) => {
                same(*a, *c, binders) && same(*b, *d, binders)
            }
            (Formula::Arrow(a, b), Formula::Arrow(c, d)) => {
                go(a, c, binders, depth + 1, fuel)? && go(b, d, binders, depth + 1, fuel)?
            }
            (Formula::Quant(q, x, a), Formula::Quant(r, y, b)) if q == r && x.ty == y.ty => {
                binders.push((x.id, y.id));
                let eq = go(a, b, binders, depth + 1, fuel)?;
                binders.pop();
                eq
            }
            _ => false,
        })
    }
    go(a, b, &mut Vec::new(), 0, &mut 100_000)
}
