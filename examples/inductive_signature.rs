//! Render one checked eliminator signature for the pinned Lean comparison.
use lojban_proof::{
    certificate,
    inductive::{
        signature, Argument, Constructor,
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
    // A base constructor followed by one recursive layer when applicable.
    let locals: Vec<_> = (0..n).collect();
    let terms: Vec<_> = constructors
        .iter()
        .enumerate()
        .map(|(tag, fields)| Constructor {
            tag,
            arguments: fields
                .iter()
                .map(|field| match *field {
                    P(i) => Argument::Local(i),
                    R => Argument::Child(0),
                })
                .collect(),
        })
        .collect();
    let (arena, reduction) = s.eliminate(&locals, &terms, terms.len() - 1).unwrap();
    let mut nodes = arena.nodes().to_vec();
    let ty = nodes.len();
    nodes.push(Expr::Sort(2));
    let bytes = certificate::encode(
        &nodes,
        &[
            Definition {
                ty,
                value: s.root(),
            },
            reduction,
        ],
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
