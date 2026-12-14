//! Boolean countermodels for the checked implication fragment only.
//! A classical countermodel refutes intuitionistic derivability as well.
//! No countermodel is not a proof, in particular for Peirce's law.
use crate::{
    shared_ir::{self, ClosedGoal, Expr, Id},
    Type, TypeId,
};

const MAX_SEARCH_ATOMS: usize = 16;
const MAX_WORK: usize = 1_000_000;
const MAX_DEPTH: usize = 64;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    InvalidGoal(shared_ir::Error),
    InvalidModel,
    Unsupported,
    Limit,
    CheckerDisagreement,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Search {
    RefutedWithModel(Vec<(u32, bool)>),
    NoCountermodelWithinBound,
    Limit,
}

fn goal_error(e: shared_ir::Error) -> Error {
    if e == shared_ir::Error::Limit {
        Error::Limit
    } else {
        Error::InvalidGoal(e)
    }
}

/// Independent evaluation of a submitted assignment against the shared
/// IR. The expected proposition comes from the caller, not the model.
/// Ok(false) means the assignment is not a countermodel.
pub fn verify(goal: &ClosedGoal, model: &[(u32, bool)]) -> Result<bool, Error> {
    if model.len() != goal.atoms().len() || model.iter().zip(goal.atoms()).any(|((a, _), b)| a != b)
    {
        return Err(Error::InvalidModel);
    }
    let nodes = goal.arena().nodes();
    let mut root = goal.root();
    // Consume exactly the explicitly declared proposition parameters.
    for _ in model {
        match nodes.get(root) {
            Some(Expr::Pi(a, b)) if nodes.get(*a) == Some(&Expr::Sort(0)) => root = *b,
            _ => return Err(Error::Unsupported),
        }
    }
    fn eval(
        nodes: &[Expr],
        id: Id,
        model: &[(u32, bool)],
        local: usize,
        depth: usize,
        fuel: &mut usize,
    ) -> Result<bool, Error> {
        if depth >= MAX_DEPTH || *fuel == 0 {
            return Err(Error::Limit);
        }
        *fuel -= 1;
        match *nodes.get(id).ok_or(Error::Unsupported)? {
            Expr::Var(i) => {
                // Implication binders may not be used as propositions.
                let atom = i.checked_sub(local).ok_or(Error::Unsupported)?;
                let pos = model
                    .len()
                    .checked_sub(atom)
                    .and_then(|n| n.checked_sub(1))
                    .ok_or(Error::Unsupported)?;
                Ok(model[pos].1)
            }
            Expr::Pi(a, b) => {
                // Evaluate both sides, even when the antecedent is false:
                // unsupported constructs cannot hide behind short circuit.
                let left = eval(nodes, a, model, local, depth + 1, fuel)?;
                let right = eval(nodes, b, model, local + 1, depth + 1, fuel)?;
                Ok(!left || right)
            }
            _ => Err(Error::Unsupported),
        }
    }
    let mut fuel = MAX_WORK;
    Ok(!eval(nodes, root, model, 0, 0, &mut fuel)?)
}

/// Enumerate Boolean assignments with a separate bottom-up evaluation
/// of the source Type arena. Every reported model is rechecked against
/// the independently lowered, kernel-checked shared IR.
pub fn find(
    types: &[Type],
    root: TypeId,
    atoms: &[u32],
    max_assignments: usize,
) -> Result<Search, Error> {
    let goal = match shared_ir::lower_implication_goal(types, root, atoms) {
        Ok(g) => g,
        Err(shared_ir::Error::Limit) => return Ok(Search::Limit),
        Err(e) => return Err(goal_error(e)),
    };
    if atoms.len() > MAX_SEARCH_ATOMS {
        return Ok(Search::Limit);
    }
    let total = 1usize << atoms.len();
    let mut values: Vec<bool> = Vec::with_capacity(types.len());
    let mut fuel = MAX_WORK;
    for bits in 0..total.min(max_assignments) {
        values.clear();
        if fuel < types.len() {
            return Ok(Search::Limit);
        }
        fuel -= types.len();
        for ty in types {
            let v = match *ty {
                Type::Atom(a) => {
                    let p = atoms
                        .binary_search(&a)
                        .map_err(|_| Error::CheckerDisagreement)?;
                    bits & (1 << p) != 0
                }
                Type::Arrow(a, b) => !values[a] || values[b],
            };
            values.push(v);
        }
        if !values[root] {
            let model: Vec<_> = atoms
                .iter()
                .enumerate()
                .map(|(i, a)| (*a, bits & (1 << i) != 0))
                .collect();
            return match verify(&goal, &model) {
                Ok(true) => Ok(Search::RefutedWithModel(model)),
                Ok(false) => Err(Error::CheckerDisagreement),
                Err(Error::Limit) => Ok(Search::Limit),
                Err(e) => Err(e),
            };
        }
    }
    Ok(if max_assignments < total {
        Search::Limit
    } else {
        Search::NoCountermodelWithinBound
    })
}
