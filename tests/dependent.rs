use lojban_proof::dependent::{check, Definition, Error::*, Expr::*};

fn def(ty: usize, value: usize) -> Definition {
    Definition { ty, value }
}

// In the same order as tests/dependent/positive.lean.
#[test]
fn lean_positive_prefixes() {
    let nodes = [
        Sort(0),
        Sort(1),
        Var(0),
        Var(1), // 0..3
        Pi(2, 3),
        Pi(1, 4),
        Lam(2, 2),
        Lam(1, 6), // 4..7 polymorphic identity
        Pi(0, 0),
        Global(0),
        App(9, 0), // 8..10 specialize to Prop
        Pi(0, 4),
        Lam(0, 6),
        Global(2), // 11..13 proposition and proof
        App(7, 2),
        Lam(1, 14), // 14..15 substitute under a binder
        Global(1),
        App(16, 13),
        Global(3), // 16..18 delta + beta
    ];
    let ds = [
        def(5, 7),
        def(8, 10),
        def(0, 11),
        def(13, 12),
        def(5, 15),
        def(17, 18),
    ];
    for n in 1..=ds.len() {
        assert_eq!(check(&nodes, &ds[..n]), Ok(()), "prefix {n}");
    }
}

#[test]
fn lean_negative_cases() {
    assert_eq!(check(&[Sort(1)], &[def(0, 0)]), Err(Mismatch));
    let wrong = [
        Sort(0),
        Var(0),
        Var(1),
        Pi(2, 2),
        Pi(0, 3),
        Pi(0, 4),
        Lam(2, 1),
        Lam(0, 6),
        Lam(0, 7),
    ];
    assert_eq!(check(&wrong, &[def(5, 8)]), Err(Mismatch));
    let bad_arg = [Sort(0), Var(0), Lam(0, 1), App(2, 0)];
    assert_eq!(check(&bad_arg, &[def(0, 3)]), Err(Mismatch));
}

#[test]
fn reject_bad_scopes_and_forward_edges() {
    for bad in [Var(usize::MAX), Var(0), Global(0), Global(1)] {
        assert_eq!(check(&[Sort(0), bad], &[def(0, 1)]), Err(Unbound));
    }
    assert_eq!(check(&[Pi(0, 0)], &[]), Err(Malformed));
    assert_eq!(
        check(&[Sort(0), Sort(1)], &[def(1, 0), def(2, 0)]),
        Err(Malformed)
    );
    assert_eq!(
        check(&[Sort(0), App(0, 0)], &[def(0, 1)]),
        Err(ExpectedFunction)
    );
    assert_eq!(
        check(&[Sort(0), Var(0), Lam(0, 1)], &[def(2, 0)]),
        Err(ExpectedSort)
    );
    // A shared local is valid inside the lambda, never at the next root.
    assert_eq!(
        check(
            &[Sort(0), Var(0), Lam(0, 1), Pi(0, 0)],
            &[def(3, 2), def(0, 1)]
        ),
        Err(Unbound)
    );
}

#[test]
fn universe_and_resource_limits() {
    assert_eq!(check(&[Sort(u32::MAX)], &[def(0, 0)]), Err(Limit));
    assert_eq!(check(&[Sort(0); 4097], &[]), Err(Limit));
    assert_eq!(check(&[], &[def(0, 0); 4097]), Err(Limit));
    let mut nodes = vec![Sort(0)];
    for i in 0..100 {
        nodes.push(Pi(0, i));
    }
    assert_eq!(check(&nodes, &[def(100, 0)]), Err(Limit));
    // Small shared DAG, exponentially many visits without a budget.
    let mut dag = vec![Sort(0)];
    for i in 0..20 {
        dag.push(Pi(i, i));
    }
    assert_eq!(check(&dag, &[def(20, 0)]), Err(Limit));
}

#[test]
fn products_distinguish_prop_from_type() {
    // ∀ A : Type, ∀ x : A, A lives in Sort 2, even though A : Sort 1.
    let nodes = [
        Sort(0),
        Sort(1),
        Sort(2),
        Var(0),
        Var(1),
        Pi(3, 4),
        Pi(1, 5),
        Pi(0, 5),
    ];
    assert_eq!(check(&nodes, &[def(2, 6)]), Ok(()));
    assert_eq!(check(&nodes, &[def(1, 6)]), Err(Mismatch));
    assert_eq!(check(&nodes, &[def(0, 7)]), Ok(()));
    assert_eq!(check(&nodes, &[def(1, 7)]), Err(Mismatch));
}

// Each case fails if one premise of a typing or conversion rule is dropped.
// They are Rust-only regressions; the Lean comparison is unchanged.
#[test]
fn rules_check_domains() {
    // def bad : Prop → Type := fun (A : Type) => Prop
    // Conversion must compare product and lambda domains.
    let nodes = [Sort(0), Sort(1), Pi(0, 1), Lam(1, 0)];
    assert_eq!(check(&nodes, &[def(2, 3)]), Err(Mismatch));

    // With f := fun (P : Prop) => P, the term f is not a type.
    // (fun (g : f → Type) => Prop) (fun (x : f) => Prop) needs the
    // lambda rule to check that its domain has a sort.
    let nodes = [
        Sort(0),
        Sort(1),
        Var(0),
        Lam(0, 2),
        Pi(3, 1),
        Lam(4, 0),
        Lam(3, 0),
        App(5, 6),
    ];
    assert_eq!(check(&nodes, &[def(1, 7)]), Err(ExpectedSort));

    // def X : Type := f → Prop needs the product rule to check its domain.
    let nodes = [Sort(0), Sort(1), Var(0), Lam(0, 2), Pi(3, 0)];
    assert_eq!(check(&nodes, &[def(1, 4)]), Err(ExpectedSort));
}
