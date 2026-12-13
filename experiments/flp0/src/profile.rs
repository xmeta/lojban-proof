pub(crate) const MAX_BYTES: usize = 4096;
pub(crate) const MAX_DEPTH: usize = 32;

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Error {
    Limit,
    Syntax,
    Ast,
    Profile,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Formula {
    Atom(u8),
    Arrow(Box<Formula>, Box<Formula>),
}

impl Formula {
    pub(crate) fn lean(&self) -> String {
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

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Parsed {
    pub formula: Formula,
    // One half-open byte range per subformula in lowering order.
    pub spans: Vec<std::ops::Range<usize>>,
}

fn formula(
    tokens: &[&str],
    pos: &mut usize,
    depth: usize,
    spans: &mut Vec<std::ops::Range<usize>>,
) -> Result<Formula, Error> {
    if depth >= MAX_DEPTH {
        return Err(Error::Limit);
    }
    let start = *pos;
    let result = match tokens.get(*pos).copied() {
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
            let a = formula(tokens, pos, depth + 1, spans)?;
            take(tokens, pos, &["kei", "cu", "nibli", "lo", "du'u"])?;
            let b = formula(tokens, pos, depth + 1, spans)?;
            take(tokens, pos, &["kei"])?;
            Ok(Formula::Arrow(Box::new(a), Box::new(b)))
        }
        _ => Err(Error::Profile),
    }?;
    spans.push(start..*pos);
    Ok(result)
}

fn take(tokens: &[&str], pos: &mut usize, expected: &[&str]) -> Result<(), Error> {
    let end = pos.checked_add(expected.len()).ok_or(Error::Limit)?;
    if tokens.get(*pos..end) != Some(expected) {
        return Err(Error::Profile);
    }
    *pos = end;
    Ok(())
}

// Raw event adapter: names must come from the pinned parser's rule table.
pub(crate) fn validate_parse(
    source: &str,
    end: i32,
    limited: bool,
    truncated: bool,
) -> Result<(), Error> {
    if source.len() > MAX_BYTES || limited || truncated {
        return Err(Error::Limit);
    }
    if end < 0 || end as usize != source.len() {
        return Err(Error::Syntax);
    }
    Ok(())
}

pub(crate) fn validate_events<'a>(
    source: &'a str,
    events: impl IntoIterator<Item = (u32, Option<&'static str>, bool, usize)>,
) -> Result<Parsed, Error> {
    if source.len() > MAX_BYTES {
        return Err(Error::Limit);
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
    for (rule_id, name, is_exit, pos) in events {
        let name = name.ok_or(Error::Ast)?;
        if pos > source.len() || !source.is_char_boundary(pos) {
            return Err(Error::Ast);
        }
        if !is_exit {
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
            stack.push((rule_id, pos, false, pos));
        } else {
            let (id, start, has_child, last_end) = stack.pop().ok_or(Error::Ast)?;
            if id != rule_id || pos < last_end || pos < start {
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
    let mut spans = Vec::new();
    let formula = formula(&tokens, &mut pos, 0, &mut spans)?;
    if pos != tokens.len() {
        return Err(Error::Profile);
    }
    // Convert token ranges only after complete consumption and AST validation.
    for span in &mut spans {
        *span = leaves[span.start].2..leaves[span.end - 1].3;
    }
    Ok(Parsed { formula, spans })
}

#[cfg(test)]
mod tests {
    use super::*;
    type E = (u32, Option<&'static str>, bool, usize);
    fn atom_events() -> Vec<E> {
        vec![
            (0, Some("text"), false, 0),
            (1, Some("GOhA"), false, 0),
            (1, Some("GOhA"), true, 5),
            (0, Some("text"), true, 5),
        ]
    }
    #[test]
    fn fixture_and_invalid_events() {
        let good = atom_events();
        assert_eq!(
            validate_events("broda", good.clone())
                .unwrap()
                .formula
                .lean(),
            "P0"
        );
        let mut cases = Vec::new();
        let mut x = good.clone();
        x[1].1 = None;
        cases.push(x);
        let mut x = good.clone();
        x[2].0 = 99;
        cases.push(x);
        let mut x = good.clone();
        x[2].3 = 6;
        cases.push(x);
        let mut x = good.clone();
        x[1].3 = 4;
        x[2].3 = 3;
        cases.push(x);
        let mut x = good.clone();
        x.remove(2);
        cases.push(x);
        let mut x = good.clone();
        x.extend(good.clone());
        cases.push(x);
        let mut x = good.clone();
        x[1].1 = Some("gismu");
        x[2].1 = Some("gismu");
        cases.push(x);
        let mut x = good.clone();
        x[3].3 = 4;
        cases.push(x);
        let mut x = good.clone();
        x.remove(1);
        x.remove(1);
        cases.push(x);
        for x in cases {
            assert_eq!(validate_events("broda", x), Err(Error::Ast));
        }
    }
    #[test]
    fn parse_status_and_byte_limit() {
        assert_eq!(validate_parse("broda", 5, false, false), Ok(()));
        assert_eq!(validate_parse("broda", 4, false, false), Err(Error::Syntax));
        assert_eq!(
            validate_parse("broda", -1, false, false),
            Err(Error::Syntax)
        );
        assert_eq!(validate_parse("broda", 5, true, false), Err(Error::Limit));
        assert_eq!(validate_parse("broda", 5, false, true), Err(Error::Limit));
        assert_eq!(
            validate_parse(&"x".repeat(MAX_BYTES), MAX_BYTES as i32, false, false),
            Ok(())
        );
        assert_eq!(
            validate_parse(
                &"x".repeat(MAX_BYTES + 1),
                (MAX_BYTES + 1) as i32,
                false,
                false
            ),
            Err(Error::Limit)
        );
    }
    #[test]
    fn formula_depth_boundary() {
        let mut source = "broda".to_string();
        for depth in 0..=MAX_DEPTH {
            let tokens: Vec<_> = source.split(' ').collect();
            let mut pos = 0;
            let result = formula(&tokens, &mut pos, 0, &mut Vec::new());
            if depth < MAX_DEPTH {
                assert!(result.is_ok(), "depth={depth}");
                assert_eq!(pos, tokens.len());
            } else {
                assert_eq!(result, Err(Error::Limit));
            }
            source = format!("lo du'u {source} kei cu nibli lo du'u broda kei");
        }
    }
}
