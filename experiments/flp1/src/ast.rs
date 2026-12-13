//! Complete, bounded event-tree validation for the fixed PEG revision.
use lojban_peg_rs::{LojbanParser, StartRule};
use std::ops::Range;

pub const MAX_BYTES: usize = 16_384;
const MAX_NODES: usize = 8192;
const MAX_AST_DEPTH: usize = 192;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Limit,
    Syntax,
    Ast,
    Unsupported,
    UnsupportedReference,
    Unbound,
    Duplicate,
    Type,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub kind: Kind,
    pub span: Range<usize>,
    pub reason: &'static str,
}
pub type Result<T> = std::result::Result<T, Diagnostic>;

pub fn error(kind: Kind, span: Range<usize>, reason: &'static str) -> Diagnostic {
    Diagnostic { kind, span, reason }
}

#[derive(Debug)]
pub struct Node {
    pub rule: &'static str,
    pub span: Range<usize>,
    pub children: Vec<Node>,
}

impl Node {
    pub fn text<'a>(&self, source: &'a str) -> &'a str {
        &source[self.span.clone()]
    }
    pub fn err(&self, kind: Kind, reason: &'static str) -> Diagnostic {
        error(kind, self.span.clone(), reason)
    }
    pub fn only(&self, rule: &str) -> Result<&Node> {
        match self.children.as_slice() {
            [child] if child.rule == rule => Ok(child),
            _ => Err(self.err(Kind::Unsupported, "unsupported AST production")),
        }
    }
    pub fn is_leaf(&self, rule: &str, source: &str, spelling: &str) -> bool {
        self.rule == rule && self.children.is_empty() && self.text(source) == spelling
    }
    pub fn shape(&self, rules: &[&str]) -> bool {
        self.children
            .iter()
            .map(|c| c.rule)
            .eq(rules.iter().copied())
    }
}

pub fn parse(parser: &mut LojbanParser, source: &str) -> Result<Node> {
    let span = 0..source.len();
    if source.len() > MAX_BYTES {
        return Err(error(Kind::Limit, span, "input byte limit"));
    }
    let end = parser.parse_bytes_ast(source.as_bytes(), StartRule::LojbanText);
    if parser.limit_error().is_some() || parser.ast_truncated() {
        return Err(error(Kind::Limit, span, "PEG limit or truncated AST"));
    }
    if end < 0 || end as usize != source.len() {
        return Err(error(
            Kind::Syntax,
            span,
            "PEG did not consume entire input",
        ));
    }
    let tree = events(
        source,
        parser
            .ast_events()
            .map(|e| (e.rule_id, e.rule_name(), e.is_exit, e.pos as usize)),
    )?;
    // The controlled profile does not normalize general whitespace, punctuation,
    // case, elisions, erasures or quotes. Permit only the exact lexical gaps
    // observed for ordinary words, explicit .i, and numeric XI compounds.
    let mut leaves = Vec::new();
    collect(&tree, &mut leaves);
    let mut prev_end = 0;
    let mut prev_rule = "";
    for (i, leaf) in leaves.iter().enumerate() {
        let gap = &source[prev_end..leaf.span.start];
        let ok = if i == 0 {
            gap.is_empty()
        } else if leaf.rule == "I" {
            gap == " ." && leaf.text(source) == "i"
        } else if gap.is_empty() {
            leaf.rule == "PA" && matches!(prev_rule, "XI" | "PA")
        } else {
            gap == " "
        };
        if !ok
            || !leaf
                .text(source)
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b == b'\'')
        {
            return Err(leaf.err(
                Kind::Unsupported,
                "noncanonical token or unaccounted source bytes",
            ));
        }
        prev_end = leaf.span.end;
        prev_rule = leaf.rule;
    }
    if leaves.is_empty() || prev_end != source.len() {
        return Err(error(
            Kind::Unsupported,
            span,
            "empty input or trailing bytes",
        ));
    }
    Ok(tree)
}

fn collect<'a>(node: &'a Node, out: &mut Vec<&'a Node>) {
    if node.children.is_empty() {
        out.push(node);
    } else {
        for c in &node.children {
            collect(c, out);
        }
    }
}

fn events(
    source: &str,
    events: impl IntoIterator<Item = (u32, Option<&'static str>, bool, usize)>,
) -> Result<Node> {
    struct Frame {
        id: u32,
        rule: &'static str,
        start: usize,
        end: usize,
        children: Vec<Node>,
    }
    let bad = || error(Kind::Ast, 0..source.len(), "invalid PEG event tree");
    let limit = || error(Kind::Limit, 0..source.len(), "event tree resource limit");
    let mut stack: Vec<Frame> = Vec::new();
    let mut root = None;
    let mut count = 0;
    for (id, name, exit, pos) in events {
        let rule = name.ok_or_else(bad)?;
        if pos > source.len() || !source.is_char_boundary(pos) {
            return Err(bad());
        }
        if !exit {
            count += 1;
            if count > MAX_NODES || stack.len() >= MAX_AST_DEPTH {
                return Err(limit());
            }
            if let Some(parent) = stack.last() {
                if pos < parent.end {
                    return Err(bad());
                }
            } else if root.is_some() || rule != "text" || pos != 0 {
                return Err(bad());
            }
            stack.push(Frame {
                id,
                rule,
                start: pos,
                end: pos,
                children: Vec::new(),
            });
        } else {
            let frame = stack.pop().ok_or_else(bad)?;
            if frame.id != id || frame.rule != rule || pos < frame.end {
                return Err(bad());
            }
            let node = Node {
                rule,
                span: frame.start..pos,
                children: frame.children,
            };
            if let Some(parent) = stack.last_mut() {
                parent.end = pos;
                if frame.start != pos {
                    parent.children.push(node);
                }
            } else {
                if pos != source.len() || root.is_some() {
                    return Err(bad());
                }
                root = Some(node);
            }
        }
    }
    if !stack.is_empty() {
        return Err(bad());
    }
    root.ok_or_else(bad)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn malformed_events_do_not_elaborate() {
        let good = [
            (0, Some("text"), false, 0),
            (1, Some("GOhA"), false, 0),
            (1, Some("GOhA"), true, 5),
            (0, Some("text"), true, 5),
        ];
        assert!(events("broda", good).is_ok());
        for (i, pos) in [(0, 1), (1, 6), (2, 6), (3, 4)] {
            let mut bad = good;
            bad[i].3 = pos;
            assert!(events("broda", bad).is_err());
        }
        assert!(events("broda", good[..3].iter().copied()).is_err());
    }
}
