//! Standalone FLP-0 experiment, not a theorem checker.
#![forbid(unsafe_code)]
use lojban_peg_rs::{LojbanParser, StartRule};

mod profile;
#[cfg(test)]
use profile::MAX_DEPTH;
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
        eprintln!("Usage: flp0 'canonical formula'");
        std::process::exit(2);
    };
    if args.next().is_some() {
        std::process::exit(2);
    }
    let mut parser = Box::new(LojbanParser::new());
    match elaborate(&mut parser, &source) {
        Ok(f) => println!("ELABORATED (not proved): {}", f.lean()),
        Err(e) => {
            eprintln!("{e:?}");
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const ID: &str = "lo du'u broda kei cu nibli lo du'u broda kei";
    #[test]
    fn atoms_and_identity() {
        let mut p = Box::new(LojbanParser::new());
        for (s, t) in [
            ("broda", "P0"),
            ("brode", "P1"),
            ("brodi", "P2"),
            (ID, "(P0 -> P0)"),
        ] {
            assert_eq!(elaborate(&mut p, s).unwrap().lean(), t);
        }
    }
    #[test]
    fn nested_association() {
        let mut p = Box::new(LojbanParser::new());
        let left = format!("lo du'u {ID} kei cu nibli lo du'u brodi kei");
        let right = format!("lo du'u brodi kei cu nibli lo du'u {ID} kei");
        assert_eq!(
            elaborate(&mut p, &left).unwrap().lean(),
            "((P0 -> P0) -> P2)"
        );
        assert_eq!(
            elaborate(&mut p, &right).unwrap().lean(),
            "(P2 -> (P0 -> P0))"
        );
    }
    #[test]
    fn reject_outside_profile_and_reuse() {
        let mut p = Box::new(LojbanParser::new());
        for s in [
            "",
            "broda ",
            " broda",
            "BRODA",
            "broda  ",
            "broda .i brode",
            "ganai broda gi broda",
            "broda si brode",
            "broda ui",
            "zo broda",
            "brode broda",
            "brodo",
            "broda\n",
            "broda\0",
            "lo du'u broda cu nibli lo du'u broda kei",
            "lo du'u broda kei cu nibli lo du'u broda",
        ] {
            assert!(elaborate(&mut p, s).is_err(), "accepted {s:?}");
            assert!(elaborate(&mut p, ID).is_ok());
        }
    }
    #[test]
    fn no_proof_claim_and_limits() {
        let mut p = Box::new(LojbanParser::new());
        assert_eq!(
            elaborate(&mut p, "lo du'u broda kei cu nibli lo du'u brode kei")
                .unwrap()
                .lean(),
            "(P0 -> P1)"
        );
        assert_eq!(
            elaborate(&mut p, &"x".repeat(MAX_BYTES + 1)),
            Err(Error::Limit)
        );
        let mut s = "broda".to_string();
        for _ in 0..MAX_DEPTH {
            s = format!("lo du'u {s} kei cu nibli lo du'u broda kei");
        }
        assert_eq!(elaborate(&mut p, &s), Err(Error::Limit));
    }
}
