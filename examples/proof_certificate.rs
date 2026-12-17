//! The certificate transport is binary stdin/stdout. No cached verdict.
use lojban_proof::{
    certificate::{encode, verify, verify_v2, MAX_BYTES, MAX_BYTES_V2},
    shared_ir::lower_implication,
    Rule, Term, Type,
};
use std::io::{Read, Write};

fn run() -> Result<(), String> {
    let mut args = std::env::args_os().skip(1);
    let mode = args
        .next()
        .ok_or("expected demo, verify, verify-v2, lean, lean-v2, slice INDEX or slice-v2 INDEX")?;
    let extended = mode == "verify-v2" || mode == "slice-v2" || mode == "lean-v2";
    let slice = if mode == "slice" || mode == "slice-v2" {
        let n = args.next().ok_or("expected declaration index")?;
        let n = n.to_str().ok_or("invalid declaration index")?;
        if n.is_empty() || !n.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid declaration index".into());
        }
        Some(
            n.parse::<usize>()
                .map_err(|_| "invalid declaration index")?,
        )
    } else {
        None
    };
    if args.next().is_some() {
        return Err("unexpected argument".into());
    }
    if mode == "demo" {
        let p = lower_implication(
            &[Type::Atom(0), Type::Arrow(0, 0)],
            &[
                Term {
                    ty: 0,
                    rule: Rule::Hyp(0),
                },
                Term {
                    ty: 1,
                    rule: Rule::Intro(0),
                },
            ],
            1,
            1,
            &[0],
        )
        .map_err(|e| format!("{e:?}"))?;
        let bytes = encode(p.arena().nodes(), &[p.declaration()]).map_err(|e| format!("{e:?}"))?;
        return std::io::stdout()
            .write_all(&bytes)
            .map_err(|e| e.to_string());
    }
    if mode != "verify"
        && mode != "verify-v2"
        && mode != "lean"
        && mode != "lean-v2"
        && slice.is_none()
    {
        return Err(
            "expected demo, verify, verify-v2, lean, lean-v2, slice INDEX or slice-v2 INDEX".into(),
        );
    }
    let max = if extended { MAX_BYTES_V2 } else { MAX_BYTES };
    let mut input = Vec::new();
    std::io::stdin()
        .take((max + 1) as u64)
        .read_to_end(&mut input)
        .map_err(|e| e.to_string())?;
    let v = (if extended {
        verify_v2(&input)
    } else {
        verify(&input)
    })
    .map_err(|e| format!("{e:?}"))?;
    if let Some(index) = slice {
        let bytes = v
            .dependency_certificate(index)
            .map_err(|e| format!("{e:?}"))?;
        std::io::stdout()
            .write_all(&bytes)
            .map_err(|e| e.to_string())?;
    } else if mode == "lean" || mode == "lean-v2" {
        let source = v.lean_candidate().map_err(|e| format!("{e:?}"))?;
        std::io::stdout()
            .write_all(source.as_bytes())
            .map_err(|e| e.to_string())?;
        eprintln!("RUST_CHECKED_ENVIRONMENT; LEAN_NOT_RUN");
    } else {
        println!(
            "RUST_CHECKED_ENVIRONMENT; {} declarations; explicit_axioms=0",
            v.definitions().len()
        );
        for (i, d) in v.dependencies().iter().enumerate() {
            println!(
                "{i}\tsort={}\tdirect={:?}\ttransitive={:?}",
                d.sort, d.direct, d.transitive
            );
        }
    }
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
