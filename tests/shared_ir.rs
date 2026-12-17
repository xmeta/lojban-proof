use lojban_proof::{
    shared_ir::{lower_implication, Arena, Error, Expr},
    Rule, Term, Type,
};

fn term(ty: usize, rule: Rule) -> Term {
    Term { ty, rule }
}

#[test]
fn explicit_parameter_order_and_binder_shift() {
    // P -> Q -> P, P and Q are distinct nonconsecutive atom IDs.
    let types = [
        Type::Atom(7),
        Type::Atom(20),
        Type::Arrow(1, 0),
        Type::Arrow(0, 2),
    ];
    let terms = [
        term(0, Rule::Hyp(1)),
        term(2, Rule::Intro(0)),
        term(3, Rule::Intro(1)),
    ];
    let proof = lower_implication(&types, &terms, 3, 2, &[7, 20]).unwrap();
    proof.check().unwrap();
    let nodes = proof.arena().nodes();
    let decl = proof.declaration();
    // Independently spell out the expected core type:
    // forall (P Q : Prop), P -> Q -> P.
    fn shape(nodes: &[Expr], id: usize) -> String {
        match nodes[id] {
            Expr::Sort(n) => format!("S{n}"),
            Expr::Var(n) => format!("v{n}"),
            Expr::Pi(a, b) => format!("pi({},{})", shape(nodes, a), shape(nodes, b)),
            Expr::Lam(a, b) => format!("lam({},{})", shape(nodes, a), shape(nodes, b)),
            Expr::App(a, b) => format!("app({},{})", shape(nodes, a), shape(nodes, b)),
            Expr::Global(_) | Expr::Eq(..) | Expr::Refl(_) | Expr::Transport(..) => {
                panic!("unexpected constructor")
            }
        }
    }
    assert_eq!(shape(nodes, decl.ty), "pi(S0,pi(S0,pi(v1,pi(v1,v3))))");
    assert_eq!(
        shape(nodes, decl.value),
        "lam(S0,lam(S0,lam(v1,lam(v1,v1))))"
    );
    let again = lower_implication(&types, &terms, 3, 2, &[7, 20]).unwrap();
    assert_eq!(again.arena().nodes(), nodes);
    assert_eq!(again.declaration().ty, decl.ty);
    assert_eq!(again.declaration().value, decl.value);
}

#[test]
fn search_witnesses_cross_kernel() {
    use lojban_proof::search::{prove, SearchResult};
    let types = [
        Type::Atom(0),
        Type::Atom(1),
        Type::Atom(2),
        Type::Arrow(0, 0), // identity
        Type::Arrow(0, 1),
        Type::Arrow(1, 2),
        Type::Arrow(0, 2),
        Type::Arrow(4, 6),
        Type::Arrow(5, 7), // composition
        Type::Arrow(1, 0),
        Type::Arrow(0, 9), // weakening
    ];
    for goal in [3, 8, 10] {
        let SearchResult::Found(w) = prove(&types, goal) else {
            panic!("missing expected witness for {goal}");
        };
        lower_implication(&w.types, &w.terms, w.goal, w.root, &[0, 1, 2])
            .unwrap()
            .check()
            .unwrap();
    }
}

#[test]
fn reject_invalid_annotations_parameters_and_arena_edges() {
    let types = [Type::Atom(3), Type::Atom(9), Type::Arrow(0, 0)];
    let terms = [term(0, Rule::Hyp(0)), term(2, Rule::Intro(0))];
    assert_eq!(
        lower_implication(&types, &terms, 2, 1, &[3]).unwrap_err(),
        Error::UnknownAtom(9)
    );
    for params in [&[9, 3][..], &[3, 3, 9][..]] {
        assert_eq!(
            lower_implication(&types, &terms, 2, 1, params).unwrap_err(),
            Error::Malformed
        );
    }
    let bad = [term(1, Rule::Hyp(0)), term(2, Rule::Intro(0))];
    assert!(matches!(
        lower_implication(&types, &bad, 2, 1, &[3, 9]),
        Err(Error::Legacy(lojban_proof::Error::TypeMismatch))
    ));
    assert!(matches!(
        lower_implication(&types, &terms, 99, 1, &[3, 9]),
        Err(Error::Legacy(lojban_proof::Error::Malformed))
    ));
    let mut arena = Arena::default();
    assert_eq!(arena.push(Expr::Pi(0, 0)), Err(Error::Malformed));
    let prop = arena.push(Expr::Sort(0)).unwrap();
    let open = arena.push(Expr::Var(0)).unwrap();
    assert_eq!(
        arena.check_closed(prop, open),
        Err(Error::Kernel(lojban_proof::dependent::Error::Unbound))
    );
    assert!(arena.check_closed(9, open).is_err());
}

#[test]
fn bounded_builder_and_parameter_limits() {
    let mut arena = Arena::default();
    for _ in 0..4096 {
        arena.push(Expr::Sort(0)).unwrap();
    }
    assert_eq!(arena.push(Expr::Sort(0)), Err(Error::Limit));
    let atoms: Vec<_> = (0..64).collect();
    assert_eq!(
        lower_implication(&[], &[], 0, 0, &atoms).unwrap_err(),
        Error::Limit
    );
    // A compact shared type DAG would explode when expanded.
    // It must yield Limit, not success or a logical rejection.
    let mut types = vec![Type::Atom(0)];
    for i in 0..14 {
        types.push(Type::Arrow(i, i));
    }
    let n = types.len() - 1;
    let terms = [term(n - 1, Rule::Hyp(0)), term(n, Rule::Intro(0))];
    assert_eq!(
        lower_implication(&types, &terms, n, 1, &[0]).unwrap_err(),
        Error::Limit
    );
}
