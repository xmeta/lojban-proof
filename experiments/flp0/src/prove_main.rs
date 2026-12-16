//! Local FLP-0 auto-proof experiment. With --explain stdout is TSV, otherwise it is candidate Lean source.
#![forbid(unsafe_code)]
mod adapter;
mod bridge;
mod profile;
mod session;
use adapter::elaborate;
use lojban_peg_rs::LojbanParser;
use profile::Error;
use std::io::{BufRead, Read, Write};

fn fail(failure: bridge::Failure) -> ! {
    let (label, code) = match failure {
        bridge::Failure::NotFound => ("NOT_FOUND", 3),
        bridge::Failure::Limit => ("LIMIT", 4),
        bridge::Failure::CheckerRejected => ("CHECKER_REJECTED", 6),
        bridge::Failure::CertificateRejected => ("CERTIFICATE_REJECTED", 6),
        bridge::Failure::ModelRejected => ("MODEL_REJECTED", 6),
        bridge::Failure::NoCountermodel => ("NO_COUNTERMODEL_WITHIN_BOUND", 3),
        bridge::Failure::Internal => ("INTERNAL_ERROR", 5),
    };
    eprintln!("{label}");
    std::process::exit(code);
}
fn main() {
    let mut args = std::env::args_os().skip(1).peekable();
    let trace = args.next_if(|arg| arg == "--explain-ir").is_some();
    let explain = trace || args.next_if(|arg| arg == "--explain").is_some();
    let model = !explain && args.next_if(|arg| arg == "--countermodel").is_some();
    let export = !explain && !model && args.next_if(|arg| arg == "--certificate").is_some();
    let recheck =
        !explain && !model && !export && args.next_if(|arg| arg == "--check-certificate").is_some();
    let model_export = !explain
        && !model
        && !export
        && !recheck
        && args
            .next_if(|arg| arg == "--countermodel-artifact")
            .is_some();
    let model_check = !explain
        && !model
        && !export
        && !recheck
        && !model_export
        && args.next_if(|arg| arg == "--check-countermodel").is_some();
    let session = !explain
        && !model
        && !export
        && !recheck
        && !model_export
        && !model_check
        && args.next_if(|arg| arg == "--session").is_some();
    let Some(source) = args.next().and_then(|s| s.into_string().ok()) else {
        eprintln!("Usage: flp0-prove [--explain-ir|--explain|--countermodel|--certificate|--check-certificate|--countermodel-artifact|--check-countermodel|--session] 'canonical formula'");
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
    if session {
        // Interactive: each response is written and flushed before the next
        // stdin line is read, so a client can wait for READY between commands.
        let (mut state, first) =
            session::Interactive::start(&parsed, &source).unwrap_or_else(|e| fail(e));
        let mut stdout = std::io::stdout().lock();
        let mut emit = |text: &str| {
            stdout
                .write_all(text.as_bytes())
                .and_then(|()| stdout.flush())
                .unwrap_or_else(|_| fail(bridge::Failure::Internal));
        };
        emit(&first);
        let mut stdin = std::io::stdin().lock();
        let mut line = Vec::new();
        loop {
            line.clear();
            // Read at most one byte past the line budget so a long line is
            // detected without buffering it.
            let n = (&mut stdin)
                .take(session::MAX_LINE_BYTES as u64 + 2)
                .read_until(b'\n', &mut line)
                .unwrap_or_else(|_| fail(bridge::Failure::Internal));
            if n == 0 {
                break;
            }
            if line.last() == Some(&b'\n') {
                line.pop();
            }
            match state.line(&line).unwrap_or_else(|e| fail(e)) {
                session::Reply::Ready(text) => emit(&text),
                session::Reply::Stopped(text) => {
                    emit(&text);
                    break;
                }
            }
        }
        match state.status() {
            session::Status::Proved => eprintln!("PROVED; RUST_VERIFIED; LEAN_NOT_RUN"),
            session::Status::Open => {
                eprintln!("OPEN; NOT_PROVED");
                std::process::exit(3);
            }
            session::Status::Limit => {
                eprintln!("LIMIT");
                std::process::exit(4);
            }
        }
        return;
    }
    if export {
        let bytes = bridge::source_certificate(&parsed, &source).unwrap_or_else(|e| fail(e));
        std::io::stdout()
            .write_all(&bytes)
            .unwrap_or_else(|_| fail(bridge::Failure::Internal));
        eprintln!("SOURCE_CERTIFICATE_EXPORTED; RUST_VERIFIED; LEAN_NOT_RUN");
        return;
    }
    if recheck {
        let mut bytes = Vec::new();
        std::io::stdin()
            .take((bridge::MAX_CERT_BYTES + 1) as u64)
            .read_to_end(&mut bytes)
            .unwrap_or_else(|_| fail(bridge::Failure::Internal));
        bridge::check_source_certificate(&parsed, &source, &bytes).unwrap_or_else(|e| fail(e));
        println!("SOURCE_CERTIFICATE_VERIFIED; RUST_VERIFIED; LEAN_NOT_RUN");
        return;
    }
    if model_export {
        let bytes = bridge::model_artifact(&parsed.formula).unwrap_or_else(|e| fail(e));
        std::io::stdout()
            .write_all(&bytes)
            .unwrap_or_else(|_| fail(bridge::Failure::Internal));
        eprintln!("REFUTED_WITH_MODEL; ARTIFACT_EXPORTED; PROOF_NOT_RUN");
        return;
    }
    if model_check {
        let mut bytes = Vec::new();
        std::io::stdin()
            .take((lojban_proof::countermodel::MAX_ARTIFACT_BYTES + 1) as u64)
            .read_to_end(&mut bytes)
            .unwrap_or_else(|_| fail(bridge::Failure::Internal));
        bridge::check_model_artifact(&parsed.formula, &bytes).unwrap_or_else(|e| fail(e));
        println!("REFUTED_WITH_MODEL; ARTIFACT_VERIFIED; PROOF_NOT_RUN");
        return;
    }
    let result = if trace {
        bridge::explain_ir(&parsed, &source)
    } else if explain {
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
        Err(e) => fail(e),
    }
}
