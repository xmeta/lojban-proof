#![forbid(unsafe_code)]
pub mod ast;
pub mod elab;
pub mod ir;
pub mod proof;
#[cfg(test)]
mod tests;

fn run() -> std::result::Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() != 4 {
        return Err("usage: flp1 explain|lean|rust ENV INDEX SOURCE".into());
    }
    use std::io::Read;
    let file = std::fs::File::open(&args[1]).map_err(|e| e.to_string())?;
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
