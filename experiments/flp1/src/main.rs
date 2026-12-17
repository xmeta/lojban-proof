#![forbid(unsafe_code)]
use std::{ffi::OsString, fmt, io::Read};

pub mod ast;
pub mod elab;
pub mod ir;
pub mod proof;
#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq)]
enum RunError {
    Usage(String),
    Input(String),
    Limit(String),
    Operational(String),
    NoModel,
}

impl RunError {
    fn exit_code(&self) -> i32 {
        match self {
            Self::Usage(_) => 2,
            Self::Input(_) => 3,
            Self::Limit(_) => 4,
            Self::Operational(_) => 5,
            Self::NoModel => 6,
        }
    }
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(message)
            | Self::Input(message)
            | Self::Limit(message)
            | Self::Operational(message) => f.write_str(message),
            Self::NoModel => f.write_str("NO_COUNTERMODEL_WITHIN_BOUND"),
        }
    }
}

fn generate_candidate(doc: &ir::Document, index: usize) -> Result<String, RunError> {
    proof::lean_candidate(doc, index)
        .map_err(|e| RunError::Operational(format!("generate Lean candidate: {e:?}")))
}

fn certificate_failure(v: proof::Verdict) -> RunError {
    let message = format!("bound certificate: {v:?}");
    match v {
        proof::Verdict::Limit => RunError::Limit(message),
        proof::Verdict::Rejected
        | proof::Verdict::Unsupported
        | proof::Verdict::UnsupportedEquality => RunError::Input(message),
        _ => RunError::Operational(message),
    }
}

fn model_failure(v: proof::Verdict) -> RunError {
    match v {
        proof::Verdict::Limit => RunError::Limit("LIMIT".into()),
        proof::Verdict::Unsupported => RunError::Input("UNSUPPORTED".into()),
        proof::Verdict::UnsupportedEquality => RunError::Input("UNSUPPORTED_EQUALITY".into()),
        proof::Verdict::Rejected => RunError::Input("COUNTERMODEL_REJECTED".into()),
        _ => RunError::Operational(format!("countermodel: {v:?}")),
    }
}

fn hypotheses(command: &str) -> proof::Hypotheses {
    if command.contains("assuming") {
        proof::Hypotheses::Earlier
    } else {
        proof::Hypotheses::None
    }
}

/// The hypotheses line of a report: which earlier statements are assumed.
fn assuming(hyps: proof::Hypotheses, index: usize) -> String {
    match hyps {
        proof::Hypotheses::None => String::new(),
        proof::Hypotheses::Earlier => format!("ASSUMING\t0..{index}\n"),
    }
}

fn run(raw_args: Vec<OsString>) -> std::result::Result<(), RunError> {
    // Report non-UTF-8 arguments as usage errors instead of panicking.
    let args = raw_args
        .into_iter()
        .map(|a| {
            a.into_string()
                .map_err(|_| RunError::Usage("arguments must be UTF-8".into()))
        })
        .collect::<std::result::Result<Vec<_>, _>>()?;
    if args.len() != 4 {
        return Err(RunError::Usage(
            "usage: flp1 explain-ir|explain|lean|rust|verify|certificate|bound-certificate|check-bound-certificate|countermodel|countermodel-artifact|check-countermodel|countermodel-assuming|countermodel-assuming-artifact|check-countermodel-assuming ENV INDEX SOURCE".into(),
        ));
    }
    // Reject special files before opening, and validate the opened handle too.
    // A path replacement must never cause a second read or elaboration.
    let meta = std::fs::symlink_metadata(&args[1])
        .map_err(|e| RunError::Operational(format!("environment metadata: {e}")))?;
    if !meta.is_file() || meta.len() > 32768 {
        return Err(RunError::Input(
            "environment must be a regular file of at most 32768 bytes".into(),
        ));
    }
    let file = std::fs::File::open(&args[1])
        .map_err(|e| RunError::Operational(format!("open environment: {e}")))?;
    if !file
        .metadata()
        .map_err(|e| RunError::Operational(format!("opened environment metadata: {e}")))?
        .is_file()
    {
        return Err(RunError::Input("environment must be a regular file".into()));
    }
    let mut bytes = Vec::new();
    file.take(32769)
        .read_to_end(&mut bytes)
        .map_err(|e| RunError::Operational(format!("read environment: {e}")))?;
    if bytes.len() > 32768 {
        return Err(RunError::Input("environment exceeds 32768 bytes".into()));
    }
    let data = String::from_utf8(bytes)
        .map_err(|e| RunError::Input(format!("environment is not UTF-8: {e}")))?;
    let env = ir::Environment::from_tsv(&data).map_err(|e| RunError::Input(format!("{e:?}")))?;
    let index = args[2]
        .parse::<usize>()
        .map_err(|_| RunError::Input("invalid index".into()))?;
    let doc = elab::elaborate(&mut lojban_peg_rs::LojbanParser::new(), &args[3], &env)
        .map_err(|e| RunError::Input(format!("{e:?}")))?;
    let s = doc
        .statements
        .get(index)
        .ok_or_else(|| RunError::Input("statement out of range".into()))?;
    match args[0].as_str() {
        "explain-ir" => {
            let trace = proof::goal_trace(&doc, index).map_err(|v| match v {
                proof::Verdict::Limit => RunError::Limit("IR_LIMIT".into()),
                proof::Verdict::Unsupported => RunError::Input("IR_UNSUPPORTED_EXISTS".into()),
                proof::Verdict::UnsupportedEquality => {
                    RunError::Input("IR_UNSUPPORTED_EQUALITY".into())
                }
                _ => RunError::Operational(format!("IR_FAILURE {v:?}")),
            })?;
            print!("{trace}");
            eprintln!("RUST_GOAL_CHECKED; PROOF_NOT_RUN; LEAN_NOT_RUN");
        }
        "explain" => {
            println!(
                "{}\t{:?}\t{}",
                index,
                s.span,
                proof::render(&s.formula)
                    .map_err(|e| RunError::Operational(format!("render formula: {e:?}")))?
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
            print!("{}", generate_candidate(&doc, index)?);
            eprintln!("ELABORATED; LEAN_NOT_RUN");
        }
        "rust" => {
            let v = proof::rust_check(&doc, index);
            println!("{v:?}");
            if v != proof::Verdict::Verified {
                return Err(RunError::Operational(format!("Rust did not verify: {v:?}")));
            }
        }
        "certificate" => {
            use std::io::Write;
            let bytes = proof::certificate(&doc, index).map_err(|e| {
                if e == proof::Verdict::UnsupportedEquality {
                    certificate_failure(e)
                } else {
                    RunError::Operational(format!("generate certificate: {e:?}"))
                }
            })?;
            std::io::stdout()
                .write_all(&bytes)
                .map_err(|e| RunError::Operational(format!("write certificate: {e}")))?;
            eprintln!(
                "RUST_CHECKED_ENVIRONMENT; LEAN_NOT_RUN; statement={index}; span={:?}",
                s.span
            );
        }
        "bound-certificate" => {
            use std::io::Write;
            let bytes = proof::bound_certificate(&doc, index, &args[3], &data)
                .map_err(certificate_failure)?;
            std::io::stdout()
                .write_all(&bytes)
                .map_err(|e| RunError::Operational(format!("write certificate: {e}")))?;
            eprintln!("BOUND_CERTIFICATE_EXPORTED; RUST_VERIFIED; LEAN_NOT_RUN");
        }
        "check-bound-certificate" => {
            let mut bytes = Vec::new();
            std::io::stdin()
                .take((proof::MAX_BOUND_BYTES + 1) as u64)
                .read_to_end(&mut bytes)
                .map_err(|e| RunError::Operational(format!("read certificate: {e}")))?;
            proof::verify_bound(&doc, index, &args[3], &data, &bytes)
                .map_err(certificate_failure)?;
            println!("BOUND_CERTIFICATE_VERIFIED; RUST_VERIFIED; LEAN_NOT_RUN");
        }
        "countermodel" | "countermodel-assuming" => {
            let hyps = hypotheses(&args[0]);
            match proof::countermodel(&doc, index, &args[3], &data, hyps).map_err(model_failure)? {
                Some((_, report)) => {
                    print!("REFUTED_WITH_MODEL\n{}{report}", assuming(hyps, index));
                    eprintln!("RUST_MODEL_CHECKED; PROOF_NOT_RUN; LEAN_NOT_RUN");
                }
                None => {
                    print!("NO_COUNTERMODEL_WITHIN_BOUND\n{}", assuming(hyps, index));
                    eprintln!("NOT_A_PROOF; domain sizes 1..={}", proof::MODEL_SIZE);
                }
            }
        }
        "countermodel-artifact" | "countermodel-assuming-artifact" => {
            use std::io::Write;
            let hyps = hypotheses(&args[0]);
            let (bytes, _) = proof::countermodel(&doc, index, &args[3], &data, hyps)
                .map_err(model_failure)?
                .ok_or(RunError::NoModel)?;
            std::io::stdout()
                .write_all(&bytes)
                .map_err(|e| RunError::Operational(format!("write countermodel: {e}")))?;
            eprintln!("COUNTERMODEL_EXPORTED; RUST_MODEL_CHECKED; LEAN_NOT_RUN");
        }
        "check-countermodel" | "check-countermodel-assuming" => {
            let hyps = hypotheses(&args[0]);
            let mut bytes = Vec::new();
            std::io::stdin()
                .take((proof::MAX_MODEL_BYTES + 1) as u64)
                .read_to_end(&mut bytes)
                .map_err(|e| RunError::Operational(format!("read countermodel: {e}")))?;
            let report = proof::check_countermodel(&doc, index, &args[3], &data, &bytes, hyps)
                .map_err(model_failure)?;
            print!(
                "COUNTERMODEL_VERIFIED; RUST_MODEL_CHECKED; LEAN_NOT_RUN\n{}{report}",
                assuming(hyps, index)
            );
        }
        "verify" => {
            // Both backends consume this exact document and statement. Do not
            // reread the environment or reparse source between checks.
            let candidate = generate_candidate(&doc, index)?;
            let verdict = proof::rust_check(&doc, index);
            print!("{candidate}");
            eprintln!("ELABORATED; LEAN_NOT_RUN; RUST={verdict:?}");
        }
        _ => return Err(RunError::Usage("invalid command".into())),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run(std::env::args_os().skip(1).collect()) {
        eprintln!("{e}");
        std::process::exit(e.exit_code());
    }
}
