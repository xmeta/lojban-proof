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
const MAX_ASSUMPTIONS: usize = 16;
const MAX_ARTIFACT_NODES: usize = 4096;
const MODEL_MAGIC: &[u8; 8] = b"LPBOOL01";
// Header, atom IDs, 17 goal headers, bounded node records, assignment bytes.
pub const MAX_ARTIFACT_BYTES: usize = 16 + 63 * 5 + 17 * 8 + MAX_ARTIFACT_NODES * 9;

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

/// Check assumptions and conclusion independently in the same valuation.
/// All assumptions must be true and the conclusion false. No search.
pub fn verify_under(
    goal: &ClosedGoal,
    assumptions: &[ClosedGoal],
    model: &[(u32, bool)],
) -> Result<bool, Error> {
    if assumptions.len() > MAX_ASSUMPTIONS {
        return Err(Error::Limit);
    }
    let mut result = verify(goal, model)?;
    for assumption in assumptions {
        if assumption.atoms() != goal.atoms() {
            return Err(Error::InvalidModel);
        }
        // Evaluate even if an earlier assumption is already false.
        result &= !verify(assumption, model)?;
    }
    Ok(result)
}

// Deterministic serialization of the independently lowered, closed goal
// arenas. No untrusted indices from the artifact are dereferenced.
fn artifact_prefix(goal: &ClosedGoal, assumptions: &[ClosedGoal]) -> Result<Vec<u8>, Error> {
    if assumptions.len() > MAX_ASSUMPTIONS || goal.atoms().len() >= 64 {
        return Err(Error::Limit);
    }
    let mut total = goal.arena().nodes().len();
    for a in assumptions {
        if a.atoms() != goal.atoms() {
            return Err(Error::InvalidModel);
        }
        total = total
            .checked_add(a.arena().nodes().len())
            .ok_or(Error::Limit)?;
    }
    if total > MAX_ARTIFACT_NODES {
        return Err(Error::Limit);
    }
    fn put(out: &mut Vec<u8>, value: usize) -> Result<(), Error> {
        out.extend(
            u32::try_from(value)
                .map_err(|_| Error::Limit)?
                .to_le_bytes(),
        );
        Ok(())
    }
    let mut out = MODEL_MAGIC.to_vec();
    put(&mut out, goal.atoms().len())?;
    put(&mut out, assumptions.len())?;
    for &atom in goal.atoms() {
        out.extend(atom.to_le_bytes());
    }
    for g in assumptions.iter().chain(std::iter::once(goal)) {
        let nodes = g.arena().nodes();
        put(&mut out, nodes.len())?;
        put(&mut out, g.root())?;
        for &expr in nodes {
            let (tag, a, b) = match expr {
                Expr::Sort(0) => (0, 0, 0),
                Expr::Var(i) => (1, i, 0),
                Expr::Pi(a, b) => (3, a, b),
                _ => return Err(Error::Unsupported),
            };
            out.push(tag);
            put(&mut out, a)?;
            put(&mut out, b)?;
        }
    }
    Ok(out)
}

/// Export a countermodel only after independently checking it.
pub fn encode_artifact(
    goal: &ClosedGoal,
    assumptions: &[ClosedGoal],
    model: &[(u32, bool)],
) -> Result<Vec<u8>, Error> {
    let mut out = artifact_prefix(goal, assumptions)?;
    if !verify_under(goal, assumptions, model)? {
        return Err(Error::InvalidModel);
    }
    out.extend(model.iter().map(|(_, value)| u8::from(*value)));
    Ok(out)
}

/// Verify the exact expected IR and assumptions and re-evaluate the
/// submitted assignment. No search, no trusted verdict field.
pub fn verify_artifact(
    goal: &ClosedGoal,
    assumptions: &[ClosedGoal],
    input: &[u8],
) -> Result<Vec<(u32, bool)>, Error> {
    if input.len() > MAX_ARTIFACT_BYTES {
        return Err(Error::Limit);
    }
    let prefix = artifact_prefix(goal, assumptions)?;
    if input.len() != prefix.len() + goal.atoms().len() || !input.starts_with(&prefix) {
        return Err(Error::InvalidModel);
    }
    let model = goal
        .atoms()
        .iter()
        .copied()
        .zip(&input[prefix.len()..])
        .map(|(atom, value)| match value {
            0 => Ok((atom, false)),
            1 => Ok((atom, true)),
            _ => Err(Error::InvalidModel),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if !verify_under(goal, assumptions, &model)? {
        return Err(Error::InvalidModel);
    }
    Ok(model)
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
    find_under(types, root, &[], atoms, max_assignments)
}

/// Deterministic Boolean search with explicit assumptions from the same
/// source arena. Report only independently checked countermodels.
pub fn find_under(
    types: &[Type],
    root: TypeId,
    assumptions: &[TypeId],
    atoms: &[u32],
    max_assignments: usize,
) -> Result<Search, Error> {
    if assumptions.len() > MAX_ASSUMPTIONS {
        return Ok(Search::Limit);
    }
    let goal = match shared_ir::lower_implication_goal(types, root, atoms) {
        Ok(g) => g,
        Err(shared_ir::Error::Limit) => return Ok(Search::Limit),
        Err(e) => return Err(goal_error(e)),
    };
    let mut checked_assumptions = Vec::new();
    for &id in assumptions {
        match shared_ir::lower_implication_goal(types, id, atoms) {
            Ok(g) => checked_assumptions.push(g),
            Err(shared_ir::Error::Limit) => return Ok(Search::Limit),
            Err(e) => return Err(goal_error(e)),
        }
    }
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
        if !values[root] && assumptions.iter().all(|&i| values[i]) {
            let model: Vec<_> = atoms
                .iter()
                .enumerate()
                .map(|(i, a)| (*a, bits & (1 << i) != 0))
                .collect();
            return match verify_under(&goal, &checked_assumptions, &model) {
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
