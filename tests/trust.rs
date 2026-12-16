use lojban_proof::dependent::{check_declarations, Declaration, Definition, Error::*, Expr::*};
use lojban_proof::trust::{audit, verify_claim, Error, Kind};

fn postulate(ty: usize) -> Declaration {
    Declaration::Postulate { ty }
}
fn def(ty: usize, value: usize) -> Declaration {
    Declaration::Definition(Definition { ty, value })
}

// 0 A : Prop                       parameter
// 1 a : A                          axiom
// 2 idA : A -> A := fun x => x     theorem using A
// 3 lemma : A := a                 theorem using the axiom directly
// 4 thm : A := idA lemma           theorem using the axiom indirectly
// 5 closed : forall P, P -> P      theorem with only local binders
const NODES: [lojban_proof::dependent::Expr; 14] = [
    Sort(0),
    Global(0),
    Var(0),
    Pi(1, 1),
    Lam(1, 2),
    Global(1),
    Global(2),
    Global(3),
    App(6, 7),
    Var(1),
    Pi(2, 9),
    Pi(0, 10),
    Lam(2, 2),
    Lam(0, 12),
];

fn decls() -> Vec<Declaration> {
    vec![
        postulate(0),
        postulate(1),
        def(3, 4),
        def(1, 5),
        def(1, 8),
        def(11, 13),
    ]
}

#[test]
fn classifies_and_tracks_indirect_axioms() {
    let report = audit(&NODES, &decls()).unwrap();
    let e = report.entries();
    let kinds: Vec<_> = e.iter().map(|e| e.kind).collect();
    use Kind::*;
    assert_eq!(
        kinds,
        [Parameter, Axiom, Theorem, Theorem, Theorem, Theorem]
    );
    assert_eq!(e[1].assumptions, [0]);
    assert_eq!(e[2].assumptions, [0]);
    assert_eq!(e[3].direct, [0, 1]);
    assert_eq!(e[4].direct, [0, 2, 3]);
    assert_eq!(e[4].transitive, [0, 1, 2, 3]);
    assert_eq!(e[4].assumptions, [0, 1]);
    // Pi/lambda binders are local hypotheses, not global assumptions.
    assert!(e[5].direct.is_empty() && e[5].assumptions.is_empty());
    let closed: Vec<_> = (0..6).map(|i| report.is_closed(i).unwrap()).collect();
    assert_eq!(closed, [false, false, false, false, false, true]);
    assert_eq!(report.is_closed(6), Err(Error::Malformed));
}

#[test]
fn changing_an_axiom_affects_exactly_its_dependents() {
    let report = audit(&NODES, &decls()).unwrap();
    assert_eq!(report.affected_by(1).unwrap(), [1, 3, 4]);
    assert_eq!(report.affected_by(0).unwrap(), [0, 1, 2, 3, 4]);
    assert_eq!(report.affected_by(5).unwrap(), [5]);
    assert_eq!(report.affected_by(6), Err(Error::Malformed));

    // Dropping the axiom and every dependent leaves the rest unchanged.
    let kept: Vec<_> = [0, 2].iter().map(|&i| decls()[i]).collect();
    let before = &report.entries()[..1];
    let after = audit(&NODES, &kept).unwrap();
    assert_eq!(&after.entries()[..1], before);
    assert_eq!(after.entries()[1], report.entries()[2]);
}

#[test]
fn rejects_forged_truncated_and_edited_reports() {
    let report = audit(&NODES, &decls()).unwrap();
    let honest = report.entries().to_vec();
    assert!(verify_claim(&NODES, &decls(), &honest).is_ok());
    assert_eq!(
        verify_claim(&NODES, &decls(), &[]).unwrap_err(),
        Error::Mismatch
    );
    assert_eq!(
        verify_claim(&NODES, &decls(), &honest[..5]).unwrap_err(),
        Error::Mismatch
    );
    let mut forged = honest.clone();
    forged[4].assumptions.clear();
    assert_eq!(
        verify_claim(&NODES, &decls(), &forged).unwrap_err(),
        Error::Mismatch
    );
    let mut relabeled = honest;
    relabeled[1].kind = Kind::Theorem;
    assert_eq!(
        verify_claim(&NODES, &decls(), &relabeled).unwrap_err(),
        Error::Mismatch
    );
}

#[test]
fn postulates_are_opaque_and_checked() {
    // A, B : Prop. fun x : A => x does not have type A -> B.
    let nodes = [Sort(0), Global(0), Global(1), Var(0), Pi(1, 2), Lam(1, 3)];
    let env = [postulate(0), postulate(0), def(4, 5)];
    assert_eq!(check_declarations(&nodes, &env), Err(Mismatch));
    // The same term checks when B is a definition that unfolds to A.
    let nodes = [Sort(0), Global(0), Global(1), Var(0), Pi(1, 2), Lam(1, 3)];
    let transparent = [postulate(0), def(0, 1), def(4, 5)];
    assert_eq!(check_declarations(&nodes, &transparent), Ok(vec![1, 1, 0]));
    let report = audit(&nodes, &transparent).unwrap();
    assert_eq!(report.entries()[1].kind, Kind::Definition);
    assert_eq!(report.entries()[2].assumptions, [0]);

    // A postulate's type must be a sort, earlier, and in range.
    let nodes = [Sort(0), Global(0), Global(1)];
    assert_eq!(
        check_declarations(&nodes, &[postulate(0), postulate(1), postulate(2)]),
        Err(ExpectedSort)
    );
    assert_eq!(check_declarations(&nodes, &[postulate(1)]), Err(Unbound));
    assert_eq!(check_declarations(&nodes, &[postulate(3)]), Err(Malformed));
    assert_eq!(
        audit(&nodes, &[postulate(1)]).unwrap_err(),
        Error::Kernel(Unbound)
    );
    // An empty environment proves nothing and has an empty report.
    assert!(audit(&nodes, &[]).unwrap().entries().is_empty());
}
