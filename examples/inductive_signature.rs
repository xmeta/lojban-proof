//! Render one checked eliminator signature for the pinned Lean comparison.
use lojban_proof::{
    certificate,
    inductive::{
        signature,
        Field::{self, Parameter as P, Recursive as R},
    },
    shared_ir::{Definition, Expr},
};
fn main() {
    let (n, constructors): (usize, &[&[Field]]) = match std::env::args().nth(1).as_deref() {
        Some("Nat") => (0, &[&[], &[R]]),
        Some("Bool") => (0, &[&[], &[]]),
        Some("List") => (1, &[&[], &[P(0), R]]),
        Some("Option") => (1, &[&[], &[P(0)]]),
        Some("Product") => (2, &[&[P(0), P(1)]]),
        Some("Sum") => (2, &[&[P(0)], &[P(1)]]),
        _ => panic!("expected Nat, Bool, List, Option, Product or Sum"),
    };
    let s = signature(n, constructors).unwrap();
    let mut nodes = s.nodes().to_vec();
    let ty = nodes.len();
    nodes.push(Expr::Sort(2));
    let bytes = certificate::encode(
        &nodes,
        &[Definition {
            ty,
            value: s.root(),
        }],
    )
    .unwrap();
    print!(
        "{}",
        certificate::verify(&bytes)
            .unwrap()
            .lean_candidate()
            .unwrap()
    );
}
