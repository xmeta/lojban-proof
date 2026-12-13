//! Standalone FLP-0 experiment, not a theorem checker.
#![forbid(unsafe_code)]
mod adapter;
use adapter::elaborate;
use lojban_peg_rs::LojbanParser;
mod profile;
#[cfg(test)]
use profile::{Error, MAX_BYTES, MAX_DEPTH};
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
        Ok(f) => println!("ELABORATED (not proved): {}", f.formula.lean()),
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
            assert_eq!(elaborate(&mut p, s).unwrap().formula.lean(), t);
        }
    }
    #[test]
    fn repeated_occurrences_keep_distinct_byte_ranges() {
        let mut p = Box::new(LojbanParser::new());
        let source = format!("lo du'u broda kei cu nibli lo du'u {ID} kei");
        let parsed = elaborate(&mut p, &source).unwrap();
        let parts: Vec<_> = parsed.spans.iter().map(|r| &source[r.clone()]).collect();
        assert_eq!(parts, ["broda", "broda", "broda", ID, &source]);
        assert!(parsed.spans[0].end < parsed.spans[1].start);
        assert!(parsed.spans[1].end < parsed.spans[2].start);
    }

    #[test]
    fn nested_association() {
        let mut p = Box::new(LojbanParser::new());
        let left = format!("lo du'u {ID} kei cu nibli lo du'u brodi kei");
        let right = format!("lo du'u brodi kei cu nibli lo du'u {ID} kei");
        assert_eq!(
            elaborate(&mut p, &left).unwrap().formula.lean(),
            "((P0 -> P0) -> P2)"
        );
        assert_eq!(
            elaborate(&mut p, &right).unwrap().formula.lean(),
            "(P2 -> (P0 -> P0))"
        );
    }
    #[test]
    fn reject_contextual_references_even_when_peg_consumes_them() {
        let mut p = Box::new(LojbanParser::new());
        for source in [
            "ko'a broda",
            "ri brode",
            "go'i",
            "lo du'u broda kei cu nibli lo du'u go'i kei",
        ] {
            // Requiring Profile excludes PEG syntax errors, limits and truncation.
            assert_eq!(elaborate(&mut p, source), Err(Error::Profile), "{source}");
            assert_eq!(elaborate(&mut p, ID).unwrap().formula.lean(), "(P0 -> P0)");
        }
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
            "unknown",
            "broda🙂",
            "broda\u{200b}",
            "broda := by sorry",
            "broda\n#print axioms flpTheorem",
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
                .formula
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

    // The pinned parser's recursion limit is reached long before the
    // profile's MAX_DEPTH, so these record the real end-to-end bound.
    #[test]
    fn pinned_parser_bounds_nesting() {
        let mut p = Box::new(LojbanParser::new());
        let nest = |levels: usize, left: bool| {
            let mut s = "broda".to_string();
            for _ in 0..levels {
                s = if left {
                    format!("lo du'u {s} kei cu nibli lo du'u broda kei")
                } else {
                    format!("lo du'u broda kei cu nibli lo du'u {s} kei")
                };
            }
            s
        };
        for (left, deepest) in [(true, 9), (false, 8)] {
            assert!(elaborate(&mut p, &nest(deepest, left)).is_ok());
            assert_eq!(
                elaborate(&mut p, &nest(deepest + 1, left)),
                Err(Error::Limit)
            );
        }
    }
}
