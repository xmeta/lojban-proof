#![forbid(unsafe_code)]

use lojban_proof::{check, Rule, Term, Type};

fn main() {
    let mut args = std::env::args_os().skip(1);
    if args.next().as_deref() != Some(std::ffi::OsStr::new("demo")) || args.next().is_some() {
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
