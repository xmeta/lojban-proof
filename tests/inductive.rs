use lojban_proof::inductive::{
    signature,
    Field::{Parameter as P, Recursive as R},
};
use lojban_proof::shared_ir::{Error, Expr};

fn render(nodes: &[Expr], id: usize, depth: usize) -> String {
    match nodes[id] {
        Expr::Sort(1) => "Type".to_string(),
        Expr::Var(i) => format!("v{}", depth - 1 - i),
        Expr::App(a, b) => format!("({} {})", render(nodes, a, depth), render(nodes, b, depth)),
        Expr::Pi(a, b) => format!(
            "(v{depth}:{}){}",
            render(nodes, a, depth),
            render(nodes, b, depth + 1)
        ),
        _ => panic!("unexpected node"),
    }
}
#[test]
fn six_families() {
    let cases:&[(usize,&[&[_]],&str)]=&[
        (0,&[&[],&[R]],"(v0:Type)(v1:v0)(v2:(v2:v0)v0)(v3:(v3:v0)Type)(v4:(v3 v1))(v5:(v5:v0)(v6:(v3 v5))(v3 (v2 v5)))(v6:v0)(v3 v6)"),
        (0,&[&[],&[]],"(v0:Type)(v1:v0)(v2:v0)(v3:(v3:v0)Type)(v4:(v3 v1))(v5:(v3 v2))(v6:v0)(v3 v6)"),
        (1,&[&[],&[P(0),R]],"(v0:Type)(v1:Type)(v2:v1)(v3:(v3:v0)(v4:v1)v1)(v4:(v4:v1)Type)(v5:(v4 v2))(v6:(v6:v0)(v7:v1)(v8:(v4 v7))(v4 ((v3 v6) v7)))(v7:v1)(v4 v7)"),
        (1,&[&[],&[P(0)]],"(v0:Type)(v1:Type)(v2:v1)(v3:(v3:v0)v1)(v4:(v4:v1)Type)(v5:(v4 v2))(v6:(v6:v0)(v4 (v3 v6)))(v7:v1)(v4 v7)"),
        (2,&[&[P(0),P(1)]],"(v0:Type)(v1:Type)(v2:Type)(v3:(v3:v0)(v4:v1)v2)(v4:(v4:v2)Type)(v5:(v5:v0)(v6:v1)(v4 ((v3 v5) v6)))(v6:v2)(v4 v6)"),
        (2,&[&[P(0)],&[P(1)]],"(v0:Type)(v1:Type)(v2:Type)(v3:(v3:v0)v2)(v4:(v4:v1)v2)(v5:(v5:v2)Type)(v6:(v6:v0)(v5 (v3 v6)))(v7:(v7:v1)(v5 (v4 v7)))(v8:v2)(v5 v8)"),
    ];
    for &(params, ctors, expected) in cases {
        let s = signature(params, ctors).unwrap();
        assert_eq!(render(s.nodes(), s.root(), 0), expected);
    }
}

#[test]
fn boundaries() {
    assert_eq!(signature(0, &[]).unwrap_err(), Error::Malformed);
    assert_eq!(signature(1, &[&[P(1)]]).unwrap_err(), Error::Malformed);
    assert_eq!(signature(usize::MAX, &[&[]]).unwrap_err(), Error::Limit);
    assert_eq!(signature(0, &[&[R; 9]]).unwrap_err(), Error::Limit);
    assert_eq!(signature(0, &[&[][..]; 17]).unwrap_err(), Error::Limit);
    signature(8, &[&[P(7); 8]]).unwrap();
    signature(0, &[&[][..]; 16]).unwrap();
    signature(0, &[&[], &[R, R]]).unwrap();
}

use lojban_proof::inductive::{
    Argument::{self, Child as C, Local as L},
    Constructor, Field,
};
fn node(tag: usize, args: &[Argument]) -> Constructor {
    Constructor {
        tag,
        arguments: args.to_vec(),
    }
}

#[test]
fn constructor_equality_and_case_selection() {
    fn compare(
        n: usize,
        ctors: &[&[Field]],
        locals: &[usize],
        terms: &[Constructor],
        calls: &[usize],
    ) {
        let s = signature(n, ctors).unwrap();
        let v = s.values(locals, terms).unwrap();
        assert!(!v.same(0, 1).unwrap());
        assert!(v.same(1, 2).unwrap());
        assert_eq!(v.case(1).unwrap().calls, calls);
        assert_eq!(v.case(1).unwrap().tag, terms[1].tag);
        assert_eq!(v.case(1).unwrap().arguments, terms[1].arguments);
        assert!(v.same(999, 999).is_err());
        assert!(v.case(terms.len()).is_err());
    }
    compare(
        0,
        &[&[], &[R]],
        &[],
        &[node(0, &[]), node(1, &[C(0)]), node(1, &[C(0)])],
        &[0],
    );
    compare(
        0,
        &[&[], &[]],
        &[],
        &[node(0, &[]), node(1, &[]), node(1, &[])],
        &[],
    );
    compare(
        1,
        &[&[], &[P(0), R]],
        &[0],
        &[node(0, &[]), node(1, &[L(0), C(0)]), node(1, &[L(0), C(0)])],
        &[0],
    );
    compare(
        1,
        &[&[], &[P(0)]],
        &[0],
        &[node(0, &[]), node(1, &[L(0)]), node(1, &[L(0)])],
        &[],
    );
    compare(
        2,
        &[&[P(0), P(1)]],
        &[0, 1, 0],
        &[
            node(0, &[L(0), L(1)]),
            node(0, &[L(2), L(1)]),
            node(0, &[L(2), L(1)]),
        ],
        &[],
    );
    compare(
        2,
        &[&[P(0)], &[P(1)]],
        &[0, 1],
        &[node(0, &[L(0)]), node(1, &[L(1)]), node(1, &[L(1)])],
        &[],
    );
}

#[test]
fn branching_preserves_hypothesis_order_and_sharing() {
    let s = signature(1, &[&[P(0)], &[R, P(0), R]]).unwrap();
    let terms = [
        node(0, &[L(0)]),
        node(0, &[L(1)]),
        node(0, &[L(0)]),
        node(1, &[C(1), L(1), C(0)]),
        node(1, &[C(1), L(1), C(2)]),
        node(1, &[C(0), L(1), C(1)]),
        node(1, &[C(3), L(1), C(3)]),
    ];
    let v = s.values(&[0, 0], &terms).unwrap();
    assert_eq!(v.case(3).unwrap().calls, [1, 0]);
    assert_eq!(v.case(6).unwrap().calls, [3, 3]);
    assert!(v.same(3, 4).unwrap());
    assert!(!v.same(3, 5).unwrap());
    let shape = render(s.nodes(), s.root(), 0);
    assert!(shape.contains("(v9:(v4 v6))(v10:(v4 v8))"), "{shape}");
}

#[test]
fn rejects_wrong_fields_and_forward_edges() {
    let s = signature(2, &[&[], &[P(0), R]]).unwrap();
    for bad in [
        node(2, &[]),
        node(1, &[]),
        node(1, &[L(1), C(0)]),
        node(1, &[L(0), C(1)]),
        node(1, &[C(0), C(0)]),
        node(1, &[L(0), L(0)]),
        node(1, &[L(2), C(0)]),
    ] {
        assert!(s.values(&[0, 1], &[node(0, &[]), bad]).is_err());
    }
    assert!(s.values(&[2], &[]).is_err());
    let mut large = vec![node(0, &[]); lojban_proof::MAX_NODES];
    s.values(&[], &large).unwrap();
    large.push(node(0, &[]));
    assert_eq!(s.values(&[], &large).unwrap_err(), Error::Limit);
}

#[test]
fn dependent_cases_recheck_and_bind_the_original_value() {
    use lojban_proof::{certificate, dependent};
    let s = signature(0, &[&[], &[R]]).unwrap();
    let terms = [node(0, &[]), node(1, &[C(0)]), node(1, &[C(1)])];
    let (arena, def) = s.eliminate(&[], &terms, 2).unwrap();
    let bytes = certificate::encode(arena.nodes(), &[def]).unwrap();
    certificate::verify(&bytes).unwrap();
    let mut nodes = arena.nodes().to_vec();
    let mut body = def.value;
    while let Expr::Lam(_, next) = nodes[body] {
        body = next;
    }
    // Swap the result for its predecessor's induction hypothesis.
    let Expr::App(_, ih) = nodes[body] else {
        panic!()
    };
    nodes[body] = nodes[ih];
    assert!(dependent::check(&nodes, &[def]).is_err());
    assert!(s.eliminate(&[], &terms, 3).is_err());
    let tree = signature(1, &[&[P(0)], &[R, P(0), R]]).unwrap();
    tree.eliminate(
        &[0, 0],
        &[
            node(0, &[L(0)]),
            node(0, &[L(1)]),
            node(1, &[C(1), L(0), C(0)]),
        ],
        2,
    )
    .unwrap();
}
