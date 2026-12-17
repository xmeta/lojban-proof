use lojban_proof::dependent::{check_declarations, Declaration, Definition, Error::*, Expr::*};
use lojban_proof::trust::{audit, remove, verify_claim, Error, Kind, MAX_ENTRIES};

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

    // Dropping a suffix keeps every remaining ordinal, so raw reuse is
    // sound here; see removal_accounts_for_positional_references.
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

fn render(nodes: &[lojban_proof::dependent::Expr], id: usize, names: &[&str]) -> String {
    match nodes[id] {
        Sort(i) => format!("Sort {i}"),
        Var(i) => format!("#{i}"),
        Global(g) => names[g].to_string(),
        Pi(a, b) => format!(
            "(Pi {} {})",
            render(nodes, a, names),
            render(nodes, b, names)
        ),
        Lam(a, b) => format!(
            "(fun {} {})",
            render(nodes, a, names),
            render(nodes, b, names)
        ),
        App(a, b) => format!("({} {})", render(nodes, a, names), render(nodes, b, names)),
        Eq(a, b) => format!(
            "({} = {})",
            render(nodes, a, names),
            render(nodes, b, names)
        ),
        Refl(a) => format!("(Eq.refl {})", render(nodes, a, names)),
        Transport(m, b, p) => format!(
            "(Eq.rec (motive := fun y _ => {} y) {} {})",
            render(nodes, m, names),
            render(nodes, b, names),
            render(nodes, p, names)
        ),
    }
}

// Review counterexample on #62: A, B, C, D : Prop and idB : B -> B.
// References are positional, so deleting A without remapping makes the
// same declaration body prove C -> C.
#[test]
fn removal_accounts_for_positional_references() {
    let nodes = [Sort(0), Global(1), Var(0), Pi(1, 1), Lam(1, 2)];
    let env = [
        postulate(0),
        postulate(0),
        postulate(0),
        postulate(0),
        def(3, 4),
    ];
    let names = ["A", "B", "C", "D", "idB"];
    let report = audit(&nodes, &env).unwrap();
    // In-place change set: nothing depends on A.
    assert_eq!(report.affected_by(0).unwrap(), [0]);
    // Deletion set: idB's reference to B shifts.
    assert_eq!(report.removal_affected(0).unwrap(), [0, 4]);
    assert_eq!(report.removal_affected(3).unwrap(), [3]);
    assert_eq!(report.removal_affected(4).unwrap(), [4]);
    assert_eq!(report.removal_affected(5), Err(Error::Malformed));

    // Raw deletion still checks, but now states a different proposition.
    let raw = audit(&nodes, &env[1..]).unwrap();
    assert_eq!(render(&nodes, 3, &names[1..]), "(Pi C C)");
    assert_eq!(raw.entries()[3].direct, [1]);

    // Checked removal remaps references and keeps statement identity.
    let removed = remove(&nodes, &env, 0).unwrap();
    assert_eq!(removed.ordinals, [None, Some(0), Some(1), Some(2), Some(3)]);
    let kept = &names[1..];
    let ty = removed.declarations[3].ty();
    assert_eq!(render(&nodes, 3, &names), "(Pi B B)");
    assert_eq!(render(&removed.nodes, ty, kept), "(Pi B B)");
    let value = removed.declarations[3].value().unwrap();
    assert_eq!(render(&removed.nodes, value, kept), "(fun B #0)");
    assert_eq!(removed.report.entries()[3].direct, [0]);

    // Removing B removes its dependent too; unreachable nodes are dropped.
    let removed = remove(&nodes, &env, 1).unwrap();
    assert_eq!(removed.ordinals, [Some(0), None, Some(1), Some(2), None]);
    assert_eq!(removed.declarations, [postulate(0); 3]);
    assert_eq!(removed.nodes, [Sort(0)]);
    assert_eq!(remove(&nodes, &env, 5).unwrap_err(), Error::Malformed);
}

#[test]
fn removal_of_an_axiom_keeps_unrelated_statements() {
    // Remove the axiom a from the main environment: lem and thm go.
    let removed = remove(&NODES, &decls(), 1).unwrap();
    assert_eq!(
        removed.ordinals,
        [Some(0), None, Some(1), None, None, Some(2)]
    );
    let old = ["A", "a", "idA", "lem", "thm", "closed"];
    let new = ["A", "idA", "closed"];
    for (o, n) in [(0, 0), (2, 1), (5, 2)] {
        let before = decls()[o];
        let after = removed.declarations[n];
        assert_eq!(
            render(&NODES, before.ty(), &old),
            render(&removed.nodes, after.ty(), &new)
        );
        assert_eq!(
            before.value().map(|v| render(&NODES, v, &old)),
            after.value().map(|v| render(&removed.nodes, v, &new))
        );
    }
    assert!(removed.report.is_closed(2).unwrap());
}

#[test]
fn audit_output_budget_is_inclusive() {
    // P : Prop, a : P, then d_k : P := d_{k-1} (d_1 = a).
    fn chain(n: usize) -> (Vec<lojban_proof::dependent::Expr>, Vec<Declaration>) {
        let mut nodes = vec![Sort(0)];
        nodes.extend((0..n - 1).map(Global));
        let mut env = vec![postulate(0), postulate(1)];
        env.extend((2..n).map(|k| def(1, k)));
        (nodes, env)
    }
    // Entries stored: a has 3; d_k has 2 direct, k transitive, 2 assumptions.
    let total = |n: usize| 3 + (2..n).map(|k| k + 4).sum::<usize>();
    let n = (2..4096)
        .take_while(|&n| total(n) <= MAX_ENTRIES)
        .last()
        .unwrap();
    let (nodes, env) = chain(n);
    assert_eq!(audit(&nodes, &env).unwrap().entries().len(), n);
    let (nodes, env) = chain(n + 1);
    assert_eq!(check_declarations(&nodes, &env).unwrap().len(), n + 1);
    assert_eq!(audit(&nodes, &env).unwrap_err(), Error::Limit);
}
