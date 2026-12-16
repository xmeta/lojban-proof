#![forbid(unsafe_code)]

use lojban_proof::{certificate, check, library, Rule, Term, Type};
use std::{ffi::OsStr, io::Write, path::Path};

const USAGE: &str = "Usage: lojban-proof demo\n       lojban-proof library-export LOCK MODULE ITEM MODULE_FILE...\n       lojban-proof library-check LOCK MODULE ITEM PROOF MODULE_FILE...\n       lojban-proof library-export-bound LOCK MODULE ITEM MODULE_FILE...\n       lojban-proof library-check-bound LOCK MODULE ITEM PROOF MODULE_FILE...";

enum Failure {
    Usage,
    Input(String),
    Operational(String),
}

fn main() {
    let result = run();
    if let Err(e) = result {
        let mut stderr = std::io::stderr().lock();
        let (code, written) = match e {
            Failure::Usage => (2, writeln!(stderr, "{USAGE}")),
            Failure::Input(message) => (3, writeln!(stderr, "NOT VERIFIED: {message}")),
            Failure::Operational(message) => (5, writeln!(stderr, "Operational error: {message}")),
        };
        // A broken diagnostic sink must never turn a classified failure
        // into a panic. Do not attempt a second diagnostic on this sink.
        let code = if written.and_then(|()| stderr.flush()).is_err() {
            5
        } else {
            code
        };
        drop(stderr);
        std::process::exit(code);
    }
}

fn output(bytes: &[u8]) -> Result<(), Failure> {
    let mut stdout = std::io::stdout().lock();
    stdout
        .write_all(bytes)
        .and_then(|()| stdout.flush())
        .map_err(|e| Failure::Operational(format!("stdout: {e}")))
}

fn library_error(e: library::Error) -> Failure {
    if e == library::Error::Io {
        Failure::Operational("could not read input file".into())
    } else {
        Failure::Input(format!("{e:?}"))
    }
}

fn run() -> Result<(), Failure> {
    let mut args = std::env::args_os().skip(1);
    let command = args.next().ok_or(Failure::Usage)?;
    if command == OsStr::new("demo") {
        if args.next().is_some() {
            return Err(Failure::Usage);
        }
        return demo();
    }
    let (checking, bound) = match command.to_str() {
        Some("library-export") => (false, false),
        Some("library-check") => (true, false),
        Some("library-export-bound") => (false, true),
        Some("library-check-bound") => (true, true),
        _ => return Err(Failure::Usage),
    };
    let lock = args.next().ok_or(Failure::Usage)?;
    let module = args.next().ok_or(Failure::Usage)?;
    let item = args.next().ok_or(Failure::Usage)?;
    let module = module.to_str().ok_or(Failure::Usage)?;
    let item = item.to_str().ok_or(Failure::Usage)?;
    let proof = if checking {
        Some(args.next().ok_or(Failure::Usage)?)
    } else {
        None
    };
    // Read at most one beyond the module count cap before opening files.
    let files: Vec<_> = args.take(library::MAX_MODULES + 1).collect();
    if files.is_empty() || files.len() > library::MAX_MODULES {
        return Err(Failure::Usage);
    }
    let paths: Vec<_> = files.iter().map(Path::new).collect();
    let linked = library::link_files(&paths, Path::new(&lock)).map_err(library_error)?;
    if let Some(proof) = proof {
        let cap = if bound {
            certificate::MAX_LINKED_BOUND_BYTES
        } else {
            certificate::MAX_BYTES
        };
        let bytes = library::read_bounded(Path::new(&proof), cap).map_err(library_error)?;
        if bound {
            certificate::verify_bound_linked_theorem(&linked, module, item, &bytes)
                .map_err(|e| Failure::Input(format!("{e:?}")))?;
            output(b"VERIFIED (exact library identity and proof closure)\n")
        } else {
            certificate::verify_linked_theorem(&linked, module, item, &bytes)
                .map_err(|e| Failure::Input(format!("{e:?}")))?;
            output(b"VERIFIED (exact standalone proof closure)\n")
        }
    } else {
        let bytes = if bound {
            certificate::export_bound_linked_theorem(&linked, module, item)
                .map_err(|e| Failure::Input(format!("{e:?}")))?
        } else {
            certificate::export_linked_theorem(&linked, module, item)
                .map_err(|e| Failure::Input(format!("{e:?}")))?
        };
        output(&bytes)
    }
}

fn demo() -> Result<(), Failure> {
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
    check(&types, &terms, 1, 1).map_err(|e| Failure::Operational(format!("{e:?}")))?;
    output(b"VERIFIED (experimental core): P -> P\n")
}
