//! Local FLP-0 auto-proof experiment. Stdout is candidate Lean source.
#![forbid(unsafe_code)]
mod bridge;
mod profile;
use lojban_peg_rs::{LojbanParser, StartRule};
use profile::{validate_events, validate_parse, Error, Formula, MAX_BYTES};

fn elaborate(parser: &mut LojbanParser, source: &str) -> Result<Formula, Error> {
    if source.len() > MAX_BYTES {
        return Err(Error::Limit);
    }
    let end = parser.parse_bytes_ast(source.as_bytes(), StartRule::LojbanText);
    validate_parse(
        source,
        end,
        parser.limit_error().is_some(),
        parser.ast_truncated(),
    )?;
    validate_events(
        source,
        parser
            .ast_events()
            .map(|e| (e.rule_id, e.rule_name(), e.is_exit, e.pos as usize)),
    )
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let Some(source) = args.next().and_then(|s| s.into_string().ok()) else {
        eprintln!("Usage: flp0-prove 'canonical formula'");
        std::process::exit(2);
    };
    if args.next().is_some() {
        std::process::exit(2);
    }
    let mut parser = Box::new(LojbanParser::new());
    let formula = match elaborate(&mut parser, &source) {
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
    match bridge::certify(&formula) {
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
