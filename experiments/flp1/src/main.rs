#![forbid(unsafe_code)]
pub mod ast;
pub mod elab;
pub mod ir;
pub mod proof;
#[cfg(test)]
mod tests;

fn run() -> std::result::Result<(), String> {
    // Report non-UTF-8 arguments as usage errors instead of panicking.
    let args = std::env::args_os()
        .skip(1)
        .map(|a| a.into_string().map_err(|_| "arguments must be UTF-8"))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    if args.len() != 4 {
        return Err("usage: flp1 explain|lean|rust|verify|certificate ENV INDEX SOURCE".into());
    }
    use std::io::Read;
    // Reject special files before opening, and validate the opened handle too.
    // A path replacement must never cause a second read or elaboration.
    let meta = std::fs::symlink_metadata(&args[1]).map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > 32768 {
        return Err("environment must be a regular file of at most 32768 bytes".into());
    }
    let file = std::fs::File::open(&args[1]).map_err(|e| e.to_string())?;
    if !file.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err("environment must be a regular file".into());
    }
    let mut data = String::new();
    file.take(32769)
        .read_to_string(&mut data)
        .map_err(|e| e.to_string())?;
    let env = ir::Environment::from_tsv(&data).map_err(|e| format!("{e:?}"))?;
    let index = args[2].parse::<usize>().map_err(|_| "invalid index")?;
    let doc = elab::elaborate(&mut lojban_peg_rs::LojbanParser::new(), &args[3], &env)
        .map_err(|e| format!("{e:?}"))?;
    let s = doc.statements.get(index).ok_or("statement out of range")?;
    match args[0].as_str() {
        "explain" => {
            println!(
                "{}\t{:?}\t{}",
                index,
                s.span,
                proof::render(&s.formula).map_err(|e| format!("{e:?}"))?
            );
            for edge in &s.references {
                println!(
                    "reference\t{:?}\t{}\t{:?}",
                    edge.span, edge.target.ordinal, edge.target_span
                );
            }
            eprintln!("ELABORATED; PROOF_NOT_RUN");
        }
        "lean" => {
            print!(
                "{}",
                proof::lean_candidate(&doc, index).map_err(|e| format!("{e:?}"))?
            );
            eprintln!("ELABORATED; LEAN_NOT_RUN");
        }
        "rust" => {
            let v = proof::rust_check(&doc, index);
            println!("{v:?}");
            if v != proof::Verdict::Verified {
                return Err("Rust did not verify".into());
            }
        }
        "certificate" => {
            use std::io::Write;
            let bytes = proof::certificate(&doc, index).map_err(|e| format!("{e:?}"))?;
            std::io::stdout()
                .write_all(&bytes)
                .map_err(|e| e.to_string())?;
            eprintln!(
                "RUST_CHECKED_ENVIRONMENT; LEAN_NOT_RUN; statement={index}; span={:?}",
                s.span
            );
        }
        "verify" => {
            // Both backends consume this exact document and statement. Do not
            // reread the environment or reparse source between checks.
            let candidate = proof::lean_candidate(&doc, index).map_err(|e| format!("{e:?}"))?;
            let verdict = proof::rust_check(&doc, index);
            print!("{candidate}");
            eprintln!("ELABORATED; LEAN_NOT_RUN; RUST={verdict:?}");
        }
        _ => return Err("invalid command".into()),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
