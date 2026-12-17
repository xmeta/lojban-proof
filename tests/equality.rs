use lojban_proof::{
    certificate,
    dependent::{self, Declaration, Definition, Error, Expr::*},
    finite_model, library, shared_ir, trust,
};

fn def(ty: usize, value: usize) -> Definition {
    Definition { ty, value }
}

// ∀ A : Type, ∀ x : A, x = x
const REFLEXIVE: [dependent::Expr; 9] = [
    Sort(1),
    Var(0),
    Var(1),
    Eq(1, 1),
    Pi(1, 3),
    Pi(0, 4),
    Refl(1),
    Lam(1, 6),
    Lam(0, 7),
];

#[test]
fn reflexivity_and_beta_delta_specialization() {
    let mut nodes = REFLEXIVE.to_vec();
    nodes.extend([
        Sort(0),
        Pi(9, 1),
        Global(0),
        App(11, 9),
        App(12, 10),
        Eq(10, 10),
        // A beta redex: (fun p : Prop => p) q
        Lam(9, 1),
        App(15, 10),
        Eq(16, 10),
        Refl(10),
        // proof of equality of proofs, with delta reduction
        Global(1),
        Eq(19, 18),
        Refl(18),
    ]);
    let ds = [def(5, 8), def(14, 13), def(17, 18), def(20, 21)];
    assert_eq!(dependent::check_classified(&nodes, &ds), Ok(vec![0; 4]));
}

#[test]
fn equality_formation_rejects_heterogeneity_and_open_terms() {
    // Prop : Type, Type : Type 1; never compare heterogeneous endpoints.
    assert_eq!(
        dependent::check(&[Sort(0), Sort(1), Eq(0, 1)], &[def(0, 2)]),
        Err(Error::Mismatch)
    );
    for expr in [Eq(1, 1), Refl(1)] {
        assert_eq!(
            dependent::check(&[Sort(0), Var(0), expr], &[def(0, 2)]),
            Err(Error::Unbound)
        );
    }
    for expr in [Eq(0, 0), Refl(0)] {
        assert_eq!(dependent::check(&[expr], &[]), Err(Error::Malformed));
        assert_eq!(
            shared_ir::Arena::default().push(expr),
            Err(shared_ir::Error::Malformed)
        );
    }
    // Invalid right endpoint even when left is well typed.
    assert_eq!(
        dependent::check(&[Sort(0), Var(0), Eq(0, 1)], &[def(0, 2)]),
        Err(Error::Unbound)
    );
    assert_eq!(
        dependent::check(&[Sort(u32::MAX), Refl(0)], &[def(0, 1)]),
        Err(Error::Limit)
    );
}

#[test]
fn rejects_reflexivity_for_distinct_endpoints_and_weakens_hypothesis() {
    // A : Type, x : A, y : A. Refl y is not a witness of x = y.
    let nodes = [
        Sort(1),
        Var(0),
        Var(1),
        Var(2),
        Eq(2, 1),
        Pi(2, 4),
        Pi(1, 5),
        Pi(0, 6),
        Refl(1),
        Lam(2, 8),
        Lam(1, 9),
        Lam(0, 10),
    ];
    assert_eq!(
        dependent::check(&nodes, &[def(7, 11)]),
        Err(Error::Mismatch)
    );

    // A : Type, x : A, h : x=x, y : A. Returning h requires lifting
    // both equality operands past h and y. Returning y must fail.
    let nodes = [
        Sort(1),
        Var(0),
        Var(1),
        Var(2),
        Eq(1, 1),
        Eq(3, 3),
        Pi(3, 5),
        Pi(4, 6),
        Pi(1, 7),
        Pi(0, 8),
        Lam(3, 2),
        Lam(4, 10),
        Lam(1, 11),
        Lam(0, 12),
        Lam(3, 1),
        Lam(4, 14),
        Lam(1, 15),
        Lam(0, 16),
    ];
    assert_eq!(dependent::check(&nodes, &[def(9, 13)]), Ok(()));
    assert_eq!(
        dependent::check(&nodes, &[def(9, 17)]),
        Err(Error::Mismatch)
    );
}

#[test]
fn audit_retains_value_only_dependencies_and_remaps_equality_nodes() {
    // unrelated : Prop, p : Prop; q is a closed proposition. Witness
    // refl ((fun _ : Prop => q) p) reduces to refl q but syntactically
    // depends on p, which the trust report must retain.
    let nodes = [
        Sort(0),
        Var(0),
        Pi(0, 1),
        Global(1),
        Lam(0, 2),
        App(4, 3),
        Eq(2, 2),
        Refl(5),
    ];
    let ds = [
        Declaration::Postulate { ty: 0 },
        Declaration::Postulate { ty: 0 },
        Declaration::Definition(def(6, 7)),
    ];
    let report = trust::audit(&nodes, &ds).unwrap();
    assert_eq!(report.entries()[2].kind, trust::Kind::Theorem);
    assert_eq!(report.entries()[2].direct, vec![1]);
    assert_eq!(report.entries()[2].assumptions, vec![1]);
    let removed = trust::remove(&nodes, &ds, 0).unwrap();
    assert_eq!(removed.report.entries()[1].assumptions, vec![0]);
    assert_eq!(removed.declarations.len(), 2);
    assert!(removed.nodes.iter().any(|x| matches!(x, Refl(_))));
    assert!(removed.nodes.iter().any(|x| matches!(x, Eq(..))));
    assert_eq!(
        trust::audit(&removed.nodes, &removed.declarations)
            .unwrap()
            .entries(),
        removed.report.entries()
    );
    let removed = trust::remove(&nodes, &ds, 1).unwrap();
    assert_eq!(removed.declarations.len(), 1);
}

#[test]
fn legacy_artifacts_fail_closed_and_native_goal_still_checks() {
    let ds = [def(5, 8)];
    assert!(dependent::check(&REFLEXIVE, &ds).is_ok());
    assert_eq!(
        certificate::encode(&REFLEXIVE, &ds),
        Err(certificate::Error::Malformed)
    );
    assert!(matches!(
        finite_model::find(&REFLEXIVE, 5, 1, 2),
        Err(finite_model::Error::Unsupported)
    ));
    let m = library::Module {
        name: "equality".into(),
        version: 1,
        imports: vec![],
        symbols: vec![],
        nodes: REFLEXIVE.to_vec(),
        items: vec![library::Item {
            name: "refl".into(),
            public: true,
            declaration: Declaration::Definition(ds[0]),
        }],
    };
    assert_eq!(library::encode(&m), Err(library::Error::Malformed));
    assert_eq!(library::lock_entry(&m), Err(library::Error::Malformed));
}
