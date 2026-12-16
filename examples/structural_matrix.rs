//! Compare actual checked Rust results with independent Lean equations.
use lojban_proof::structural::{Family::*, Fold, Op::*};

fn main() {
    println!(
        r#"def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def digits : List Nat → Nat
  | [] => 4
  | x :: xs => 10 * digits xs + x
"#
    );
    let add = Fold::check(
        Nat,
        &[Parameter],
        &[Field(0), Recur(0), Literal(1), Add(1, 2)],
    )
    .unwrap();
    let mul = Fold::check(
        Nat,
        &[Literal(0)],
        &[Field(0), Recur(0), Parameter, Add(1, 2)],
    )
    .unwrap();
    let fact = Fold::check(
        Nat,
        &[Literal(1)],
        &[Field(0), Recur(0), Scrutinee, Mul(1, 2)],
    )
    .unwrap();
    for n in 0..=10 {
        for (expr, result) in [
            (format!("{n} + 7"), add.nat(n, 7)),
            (format!("{n} * 7"), mul.nat(n, 7)),
            (format!("fact {n}"), fact.nat(n, 0)),
        ] {
            println!("example : {expr} = {} := by decide", result.unwrap());
        }
    }
    let length = Fold::check(
        List,
        &[Literal(0)],
        &[Field(1), Recur(0), Literal(1), Add(1, 2)],
    )
    .unwrap();
    let digits = Fold::check(
        List,
        &[Parameter],
        &[
            Field(1),
            Alias(0),
            Recur(1),
            Literal(10),
            Mul(2, 3),
            Field(0),
            Add(4, 5),
        ],
    )
    .unwrap();
    let map = lojban_proof::structural::ListMap::check(&[
        Field(0),
        Parameter,
        Mul(0, 1),
        Literal(1),
        Add(2, 3),
    ])
    .unwrap();
    for xs in [&[][..], &[0], &[1, 2, 3], &[3, 2, 1], &[8, 0, 5, 8]] {
        println!(
            "example : List.length ({xs:?} : List Nat) = {} := by decide",
            length.list(xs, 0).unwrap()
        );
        println!(
            "example : List.map (fun x : Nat => x * 2 + 1) {xs:?} = {:?} := by decide",
            map.apply(xs, 2).unwrap()
        );
        println!(
            "example : digits {xs:?} = {} := by decide",
            digits.list(xs, 4).unwrap()
        );
    }
}
