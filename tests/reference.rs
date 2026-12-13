//! Differential checks on small, well-formed arenas only.
use lojban_proof::{check, Error, Rule, Term, Type};

#[derive(Debug, PartialEq)]
enum Formula {
    Atom(u32),
    Arrow(Box<Formula>, Box<Formula>),
}

// Expand the tiny type DAG literally. Equality never uses arena IDs.
fn expand(types: &[Type], id: usize) -> Formula {
    match types[id] {
        Type::Atom(n) => Formula::Atom(n),
        Type::Arrow(a, b) => Formula::Arrow(Box::new(expand(types, a)), Box::new(expand(types, b))),
    }
}

// Synthesize each result from its premises, then validate the annotation.
// The nearest assumption comes first. Each branch gets an immutable scope.
fn infer<'a>(
    types: &'a [Formula],
    terms: &[Term],
    id: usize,
    scope: &[&'a Formula],
) -> Option<&'a Formula> {
    let term = terms[id];
    let declared = &types[term.ty];
    let result = match term.rule {
        Rule::Hyp(i) => *scope.get(i)?,
        Rule::Intro(body) => {
            let Formula::Arrow(a, b) = declared else {
                return None;
            };
            let mut inner = vec![a.as_ref()];
            inner.extend_from_slice(scope);
            if infer(types, terms, body, &inner)? != b.as_ref() {
                return None;
            }
            declared
        }
        Rule::Apply(f, x) => {
            let Formula::Arrow(a, b) = infer(types, terms, f, scope)? else {
                return None;
            };
            if infer(types, terms, x, scope)? != a.as_ref() {
                return None;
            }
            b.as_ref()
        }
    };
    (result == declared).then_some(result)
}

fn compare(types: &[Type], formulas: &[Formula], terms: &[Term]) -> usize {
    let root = terms.len() - 1;
    let inferred = infer(formulas, terms, root, &[]);
    for (goal, formula) in formulas.iter().enumerate() {
        let actual = check(types, terms, goal, root);
        assert!(
            matches!(actual, Ok(()) | Err(Error::Unbound | Error::TypeMismatch)),
            "{actual:?} for {terms:?}"
        );
        assert_eq!(
            actual.is_ok(),
            inferred == Some(formula),
            "goal {goal}, {terms:?}, {actual:?}"
        );
    }
    usize::from(inferred.is_some())
}

// Generate postorder trees. A right subtree follows all nodes of its left sibling.
fn trees(size: usize, offset: usize, width: usize) -> Vec<Vec<Term>> {
    let mut out = Vec::new();
    let mut emit = |children: &[Term], rule| {
        for ty in 0..width {
            let mut terms = children.to_vec();
            terms.push(Term { ty, rule });
            out.push(terms);
        }
    };
    let root = offset + size - 1;
    if size == 1 {
        emit(&[], Rule::Hyp(0));
        emit(&[], Rule::Hyp(1));
    } else {
        for body in trees(size - 1, offset, width) {
            emit(&body, Rule::Intro(root - 1));
        }
        for left in 1..size - 1 {
            let args = trees(size - 1 - left, offset + left, width);
            for f in trees(left, offset, width) {
                for arg in &args {
                    let mut children = f.clone();
                    children.extend_from_slice(arg);
                    emit(&children, Rule::Apply(offset + left - 1, root - 1));
                }
            }
        }
    }
    out
}

#[test]
fn exhaustive_small_proof_trees() {
    use Type::*;
    let types = [Atom(0), Atom(1), Arrow(0, 1), Arrow(2, 2), Arrow(0, 0)];
    let formulas: Vec<_> = (0..types.len()).map(|i| expand(&types, i)).collect();
    let mut counts = Vec::new();
    for size in 1..=5 {
        let cases = trees(size, 0, types.len());
        let accepted: usize = cases
            .iter()
            .map(|terms| compare(&types, &formulas, terms))
            .sum();
        counts.push((cases.len(), accepted));
    }
    assert_eq!(counts, [(10, 0), (50, 2), (750, 0), (8750, 0), (131250, 5)]);
}

#[test]
fn shared_hypothesis_is_reinterpreted_under_each_binder() {
    use Rule::*;
    use Type::*;
    // Two representations of P and P -> P. The same leaf is used both
    // inside the identity function and as its argument in the outer scope.
    let types = [
        Atom(0),
        Atom(1),
        Atom(0),
        Arrow(0, 2),
        Arrow(2, 0),
        Arrow(1, 0),
    ];
    let formulas: Vec<_> = (0..types.len()).map(|i| expand(&types, i)).collect();
    for (ty, expected) in [(4, 1), (5, 0)] {
        let terms = [
            Term {
                ty: 2,
                rule: Hyp(0),
            },
            Term {
                ty: 3,
                rule: Intro(0),
            },
            Term {
                ty: 0,
                rule: Apply(1, 0),
            },
            Term { ty, rule: Intro(2) },
        ];
        assert_eq!(compare(&types, &formulas, &terms), expected);
    }
}
