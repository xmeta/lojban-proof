//! Emit a fixed product universe matrix and the Rust verdict on each row.
use lojban_proof::dependent::{check, Definition, Error, Expr::*};

fn main() {
    for i in 0..=3 {
        for j in 0..=3 {
            for level in 0..=4 {
                // Under A, B, x : A, the index of B is 1.
                let nodes = [
                    Sort(i),
                    Sort(j),
                    Var(1),
                    Pi(2, 2),
                    Pi(1, 3),
                    Pi(0, 4),
                    Sort(level),
                ];
                let verdict = match check(&nodes, &[Definition { ty: 6, value: 5 }]) {
                    Ok(()) => "ok",
                    Err(Error::Mismatch) => "mismatch",
                    other => panic!("unexpected verdict {other:?}"),
                };
                println!("{verdict}\tdef case{i}{j}{level} : Sort {level} := ∀ (A : Sort {i}) (B : Sort {j}), A → B");
            }
        }
    }
}
