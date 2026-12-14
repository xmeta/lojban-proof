//! Bridge from the restricted profile to the untrusted search and checked core.
use crate::profile::{Formula, MAX_DEPTH};
use lojban_proof::{
    check,
    search::{prove, SearchResult, Witness},
    Rule, Type, MAX_NODES,
};

const MAX_LEAN_BYTES: usize = 65_536;
const MAX_RENDER_DEPTH: usize = 128;

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Failure {
    NotFound,
    Limit,
    CheckerRejected,
    Internal,
}

fn checker_failure(error: lojban_proof::Error) -> Failure {
    match error {
        lojban_proof::Error::Limit => Failure::Limit,
        _ => Failure::CheckerRejected,
    }
}

fn lower(formula: &Formula, types: &mut Vec<Type>, depth: usize) -> Result<usize, Failure> {
    if depth >= MAX_DEPTH {
        return Err(Failure::Limit);
    }
    let ty = match formula {
        Formula::Atom(n @ 0..=2) => Type::Atom(u32::from(*n)),
        Formula::Atom(_) => return Err(Failure::Internal),
        Formula::Arrow(a, b) => {
            let a = lower(a, types, depth + 1)?;
            let b = lower(b, types, depth + 1)?;
            Type::Arrow(a, b)
        }
    };
    if types.len() >= MAX_NODES {
        return Err(Failure::Limit);
    }
    let id = types.len();
    types.push(ty);
    Ok(id)
}

struct Output(String);

impl Output {
    fn push(&mut self, text: &str) -> Result<(), Failure> {
        if self.0.len().saturating_add(text.len()) > MAX_LEAN_BYTES {
            return Err(Failure::Limit);
        }
        self.0.push_str(text);
        Ok(())
    }

    fn ty(&mut self, types: &[Type], id: usize, depth: usize) -> Result<(), Failure> {
        if depth >= MAX_RENDER_DEPTH {
            return Err(Failure::Limit);
        }
        match *types.get(id).ok_or(Failure::Internal)? {
            Type::Atom(n @ 0..=2) => self.push(&format!("P{n}")),
            Type::Atom(_) => Err(Failure::Internal),
            Type::Arrow(a, b) => {
                self.push("(")?;
                self.ty(types, a, depth + 1)?;
                self.push(" -> ")?;
                self.ty(types, b, depth + 1)?;
                self.push(")")
            }
        }
    }

    fn term(
        &mut self,
        witness: &Witness,
        id: usize,
        binders: usize,
        depth: usize,
    ) -> Result<(), Failure> {
        if depth >= MAX_RENDER_DEPTH {
            return Err(Failure::Limit);
        }
        let node = *witness.terms.get(id).ok_or(Failure::Internal)?;
        match node.rule {
            Rule::Hyp(index) => {
                let name = binders
                    .checked_sub(index)
                    .and_then(|n| n.checked_sub(1))
                    .ok_or(Failure::Internal)?;
                self.push(&format!("h{name}"))
            }
            Rule::Intro(body) => {
                let Some(Type::Arrow(domain, _)) = witness.types.get(node.ty) else {
                    return Err(Failure::Internal);
                };
                self.push(&format!("(fun (h{binders} : "))?;
                self.ty(&witness.types, *domain, 0)?;
                self.push(") => ")?;
                self.term(witness, body, binders + 1, depth + 1)?;
                self.push(")")
            }
            Rule::Apply(f, a) => {
                self.push("(")?;
                self.term(witness, f, binders, depth + 1)?;
                self.push(" ")?;
                self.term(witness, a, binders, depth + 1)?;
                self.push(")")
            }
        }
    }
}

/// Report source slices separately from the executable Lean output.
pub(crate) fn explain(parsed: &crate::profile::Parsed, source: &str) -> Result<String, Failure> {
    let mut types = Vec::new();
    let goal = lower(&parsed.formula, &mut types, 0)?;
    if types.len() != parsed.spans.len() || parsed.spans[goal] != (0..source.len()) {
        return Err(Failure::Internal);
    }
    let mut out = Output(String::new());
    out.push("id\tbytes\tsource\tir\tlean\n")?;
    for (id, range) in parsed.spans.iter().enumerate() {
        let text = source.get(range.clone()).ok_or(Failure::Internal)?;
        out.push(&format!("{id}\t{range:?}\t{text}\t{:?}\t", types[id]))?;
        out.ty(&types, id, 0)?;
        out.push("\n")?;
    }
    Ok(out.0)
}

/// Produce Lean source only after the Rust kernel checks a witness at the
/// original FLP proposition. Success does NOT mean Lean has run.
pub(crate) fn certify(formula: &Formula) -> Result<String, Failure> {
    let mut types = Vec::new();
    let goal = lower(formula, &mut types, 0)?;
    let witness = match prove(&types, goal) {
        SearchResult::Found(w) => w,
        SearchResult::NotFound => return Err(Failure::NotFound),
        SearchResult::Limit => return Err(Failure::Limit),
        SearchResult::CheckerRejected(error) => return Err(checker_failure(error)),
        SearchResult::Malformed => {
            return Err(Failure::Internal);
        }
    };
    check(&witness.types, &witness.terms, witness.goal, witness.root).map_err(checker_failure)?;
    // Independently compare the original source-derived formula to the
    // search goal, rather than trusting the search's selected theorem.
    let mut original = Output(String::new());
    original.ty(&types, goal, 0)?;
    let mut selected = Output(String::new());
    selected.ty(&witness.types, witness.goal, 0)?;
    if original.0 != selected.0 || original.0 != formula.lean() {
        return Err(Failure::Internal);
    }
    let mut out = Output(String::new());
    out.push("set_option warningAsError true\nset_option linter.unusedVariables false\n")?;
    out.push("theorem flpTheorem (P0 P1 P2 : Prop) : ")?;
    out.push(&original.0)?;
    out.push(" := ")?;
    out.term(&witness, witness.root, 0, 0)?;
    out.push("\n#print axioms flpTheorem\n")?;
    Ok(out.0)
}

/// Explicit finite-model mode, separate from proof search.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn countermodel(formula: &Formula) -> Result<String, Failure> {
    use lojban_proof::countermodel::{find, Search};
    let mut types = Vec::new();
    let goal = lower(formula, &mut types, 0)?;
    match find(&types, goal, &[0, 1, 2], 8).map_err(|_| Failure::Internal)? {
        Search::RefutedWithModel(model) => {
            let mut out = String::from("REFUTED_WITH_MODEL\n");
            for (a, value) in model {
                out.push_str(&format!("P{a}={value}\n"));
            }
            Ok(out)
        }
        Search::NoCountermodelWithinBound => Ok("NO_COUNTERMODEL_WITHIN_BOUND\n".into()),
        Search::Limit => Err(Failure::Limit),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explanation_checks_spans_and_never_proves() {
        let mut parsed = crate::profile::Parsed {
            formula: Formula::Atom(0),
            spans: vec![0..5],
        };
        assert_eq!(
            explain(&parsed, "broda").unwrap(),
            "id\tbytes\tsource\tir\tlean\n0\t0..5\tbroda\tAtom(0)\tP0\n"
        );
        parsed.spans.clear();
        assert_eq!(explain(&parsed, "broda"), Err(Failure::Internal));
    }

    #[test]
    fn checker_limits_are_distinct_from_rejections() {
        use lojban_proof::Error::*;
        assert_eq!(checker_failure(Limit), Failure::Limit);
        for error in [Unbound, TypeMismatch, Malformed] {
            assert_eq!(checker_failure(error), Failure::CheckerRejected);
        }
    }

    fn arrow(a: Formula, b: Formula) -> Formula {
        Formula::Arrow(Box::new(a), Box::new(b))
    }

    #[test]
    fn identity_and_original_goal() {
        let f = arrow(Formula::Atom(0), Formula::Atom(0));
        let s = certify(&f).unwrap();
        assert!(s.contains(": (P0 -> P0) := (fun (h0 : P0) => h0)\n"));
        assert!(s.ends_with("#print axioms flpTheorem\n"));
    }

    #[test]
    fn no_proof_is_not_a_theorem() {
        assert_eq!(
            certify(&arrow(Formula::Atom(0), Formula::Atom(1))),
            Err(Failure::NotFound)
        );
        assert_eq!(certify(&Formula::Atom(3)), Err(Failure::Internal));
    }

    #[test]
    fn finite_model_mode_is_separate_from_proof_search() {
        let p = || Formula::Atom(0);
        let q = || Formula::Atom(1);
        assert_eq!(
            countermodel(&arrow(p(), q())).unwrap(),
            "REFUTED_WITH_MODEL\nP0=true\nP1=false\nP2=false\n"
        );
        assert_eq!(
            countermodel(&arrow(p(), p())).unwrap(),
            "NO_COUNTERMODEL_WITHIN_BOUND\n"
        );
        let peirce = arrow(arrow(arrow(p(), q()), p()), p());
        assert_eq!(
            countermodel(&peirce).unwrap(),
            "NO_COUNTERMODEL_WITHIN_BOUND\n"
        );
        assert!(certify(&peirce).is_err());
    }

    #[test]
    fn composition_and_binders() {
        let p = || Formula::Atom(0);
        let q = || Formula::Atom(1);
        let r = || Formula::Atom(2);
        let f = arrow(arrow(q(), r()), arrow(arrow(p(), q()), arrow(p(), r())));
        let s = certify(&f).unwrap();
        assert!(s.contains(": ((P1 -> P2) -> ((P0 -> P1) -> (P0 -> P2))) :="));
        assert!(s.contains("(h0 (h1 h2))"));
    }

    #[test]
    fn resource_bounds() {
        let mut f = Formula::Atom(1);
        for _ in 0..MAX_DEPTH {
            f = arrow(Formula::Atom(0), f);
        }
        assert_eq!(certify(&f), Err(Failure::Limit));
        let mut out = Output(String::new());
        out.push(&"x".repeat(MAX_LEAN_BYTES)).unwrap();
        assert_eq!(out.push("x"), Err(Failure::Limit));
        assert_eq!(out.0.len(), MAX_LEAN_BYTES);
        // A small, heavily shared type DAG can expand exponentially.
        let mut types = vec![Type::Atom(0)];
        for i in 0..20 {
            types.push(Type::Arrow(i, i));
        }
        assert_eq!(Output(String::new()).ty(&types, 20, 0), Err(Failure::Limit));
    }
}
