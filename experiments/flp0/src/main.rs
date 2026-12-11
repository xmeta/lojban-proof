//! Standalone FLP-0 experiment, not a theorem checker.
#![forbid(unsafe_code)]
use lojban_peg_rs::{LojbanParser, StartRule};

const MAX_BYTES: usize = 4096;
const MAX_DEPTH: usize = 32;

#[derive(Debug, PartialEq, Eq)]
enum Error {
    Limit,
    Syntax,
    Ast,
    Profile,
}

#[derive(Debug, PartialEq, Eq)]
enum Formula {
    Atom(u8),
    Arrow(Box<Formula>, Box<Formula>),
}

impl Formula {
    fn lean(&self) -> String {
        match self {
            Self::Atom(n) => format!("P{n}"),
            Self::Arrow(a, b) => format!("({} -> {})", a.lean(), b.lean()),
        }
    }
}

fn expected_rule(word: &str) -> Option<&'static str> {
    match word {
        "broda" | "brode" | "brodi" => Some("GOhA"),
        "lo" => Some("LE"),
        "du'u" => Some("NU"),
        "kei" => Some("KEI"),
        "cu" => Some("CU"),
        "nibli" => Some("gismu"),
        _ => None,
    }
}

fn formula(tokens: &[&str], pos: &mut usize, depth: usize) -> Result<Formula, Error> {
    if depth >= MAX_DEPTH {
        return Err(Error::Limit);
    }
    match tokens.get(*pos).copied() {
        Some("broda" | "brode" | "brodi") => {
            let n = match tokens[*pos] {
                "broda" => 0,
                "brode" => 1,
                _ => 2,
            };
            *pos += 1;
            Ok(Formula::Atom(n))
        }
        Some("lo") => {
            take(tokens, pos, &["lo", "du'u"])?;
            let a = formula(tokens, pos, depth + 1)?;
            take(tokens, pos, &["kei", "cu", "nibli", "lo", "du'u"])?;
            let b = formula(tokens, pos, depth + 1)?;
            take(tokens, pos, &["kei"])?;
            Ok(Formula::Arrow(Box::new(a), Box::new(b)))
        }
        _ => Err(Error::Profile),
    }
}

fn take(tokens: &[&str], pos: &mut usize, expected: &[&str]) -> Result<(), Error> {
    let end = pos.checked_add(expected.len()).ok_or(Error::Limit)?;
    if tokens.get(*pos..end) != Some(expected) {
        return Err(Error::Profile);
    }
    *pos = end;
    Ok(())
}

fn elaborate(parser: &mut LojbanParser, source: &str) -> Result<Formula, Error> {
    if source.len() > MAX_BYTES {
        return Err(Error::Limit);
    }
    let end = parser.parse_bytes_ast(source.as_bytes(), StartRule::LojbanText);
    if parser.limit_error().is_some() || parser.ast_truncated() {
        return Err(Error::Limit);
    }
    if end < 0 || end as usize != source.len() {
        return Err(Error::Syntax);
    }
    // Require exact canonical spelling; no normalization or skipped tokens.
    let mut words = Vec::new();
    let mut offset = 0;
    for word in source.split(' ') {
        let rule = expected_rule(word).ok_or(Error::Profile)?;
        words.push((word, rule, offset, offset + word.len()));
        offset += word.len() + 1;
    }
    // Validate the complete event tree and extract nonempty terminal leaves.
    let mut stack: Vec<(u32, usize, bool, usize)> = Vec::new();
    let mut leaves = Vec::new();
    let mut roots = 0;
    for event in parser.ast_events() {
        let name = event.rule_name().ok_or(Error::Ast)?;
        let pos = event.pos as usize;
        if pos > source.len() || !source.is_char_boundary(pos) {
            return Err(Error::Ast);
        }
        if !event.is_exit {
            if let Some(parent) = stack.last_mut() {
                if pos < parent.3 {
                    return Err(Error::Ast);
                }
                parent.2 = true;
            } else {
                roots += 1;
                if roots != 1 || name != "text" || pos != 0 {
                    return Err(Error::Ast);
                }
            }
            stack.push((event.rule_id, pos, false, pos));
        } else {
            let (id, start, has_child, last_end) = stack.pop().ok_or(Error::Ast)?;
            if id != event.rule_id || pos < last_end || pos < start {
                return Err(Error::Ast);
            }
            if let Some(parent) = stack.last_mut() {
                parent.3 = pos;
            } else if pos != source.len() {
                return Err(Error::Ast);
            }
            if !has_child && start != pos {
                leaves.push((&source[start..pos], name, start, pos));
            }
        }
    }
    if roots != 1 || !stack.is_empty() || leaves != words {
        return Err(Error::Ast);
    }
    let tokens: Vec<_> = leaves.iter().map(|t| t.0).collect();
    let mut pos = 0;
    let result = formula(&tokens, &mut pos, 0)?;
    if pos != tokens.len() {
        return Err(Error::Profile);
    }
    Ok(result)
}

fn main() {
    let mut args = std::env::args().skip(1);
    let Some(source) = args.next() else {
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
