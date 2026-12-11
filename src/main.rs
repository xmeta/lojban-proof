#![forbid(unsafe_code)]

use lojban_proof::{check, Rule, Term, Type};

fn main() {
    if std::env::args().skip(1).collect::<Vec<_>>() != ["demo"] {
        eprintln!("Usage: lojban-proof demo (built-in proof only; no source-language input yet)");
        std::process::exit(2);
    }
    let types = [Type::Atom(0), Type::Arrow(0, 0)];
    let terms = [
        Term {
            ty: 0,
            rule: Rule::Hyp(0),
        },
        Term {
            ty: 1,
            rule: Rule::Intro(0),
        },
    ];
    match check(&types, &terms, 1, 1) {
        Ok(()) => println!("VERIFIED (experimental core): P -> P"),
        Err(e) => {
            eprintln!("{e:?}");
            std::process::exit(1);
        }
    }
}
