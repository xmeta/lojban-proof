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
