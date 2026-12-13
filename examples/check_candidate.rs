//! One fixed goal argument, one bounded model completion on stdin.
#![forbid(unsafe_code)]
#[path = "candidate/core.rs"]
mod candidate;
use std::io::{self, Read};
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let Some(goal) = args.next().and_then(|s| s.into_string().ok()) else {
        return ExitCode::from(2);
    };
    if args.next().is_some() {
        return ExitCode::from(2);
    }
    let mut proof = String::new();
    if io::stdin()
        .take(candidate::BYTES as u64 + 1)
        .read_to_string(&mut proof)
        .is_err()
    {
        return ExitCode::from(2);
    }
    match candidate::verify(&goal, &proof) {
        Ok(()) => {
            println!("VERIFIED");
            ExitCode::SUCCESS
        }
        Err(lojban_proof::Error::Limit) => {
            eprintln!("LIMIT");
            ExitCode::from(4)
        }
        Err(e) => {
            eprintln!("REJECTED {e:?}");
            ExitCode::FAILURE
        }
    }
}
