//! Local FLP-0 auto-proof experiment. With --explain stdout is TSV, otherwise it is candidate Lean source.
#![forbid(unsafe_code)]
mod adapter;
mod bridge;
mod profile;
use adapter::elaborate;
use lojban_peg_rs::LojbanParser;
use profile::Error;
fn main() {
    let mut args = std::env::args_os().skip(1).peekable();
    let explain = args.next_if(|arg| arg == "--explain").is_some();
    let model = !explain && args.next_if(|arg| arg == "--countermodel").is_some();
    let Some(source) = args.next().and_then(|s| s.into_string().ok()) else {
        eprintln!("Usage: flp0-prove [--explain|--countermodel] 'canonical formula'");
        std::process::exit(2);
    };
    if args.next().is_some() {
        std::process::exit(2);
    }
    let mut parser = Box::new(LojbanParser::new());
    let parsed = match elaborate(&mut parser, &source) {
        Ok(f) => f,
        Err(Error::Limit) => {
            eprintln!("LIMIT");
            std::process::exit(4);
        }
        Err(e) => {
            eprintln!("INPUT_REJECTED: {e:?}");
            std::process::exit(1);
        }
    };
    let result = if explain {
        bridge::explain(&parsed, &source)
    } else if model {
        bridge::countermodel(&parsed.formula)
    } else {
        bridge::certify(&parsed.formula)
    };
    match result {
        Ok(report) if explain => {
            eprintln!("ELABORATED; PROOF_NOT_RUN");
            print!("{report}");
        }
        Ok(report) if model => {
            eprintln!("ELABORATED; MODEL_SEARCH_COMPLETE; PROOF_NOT_RUN");
            print!("{report}");
        }
        Ok(lean) => {
            eprintln!("RUST_VERIFIED; LEAN_NOT_RUN");
            print!("{lean}");
        }
        Err(bridge::Failure::NotFound) => {
            eprintln!("NOT_FOUND");
            std::process::exit(3);
        }
        Err(bridge::Failure::Limit) => {
            eprintln!("LIMIT");
            std::process::exit(4);
        }
        Err(bridge::Failure::CheckerRejected) => {
            eprintln!("CHECKER_REJECTED");
            std::process::exit(6);
        }
        Err(bridge::Failure::Internal) => {
            eprintln!("INTERNAL_ERROR");
            std::process::exit(5);
        }
    }
}
