//! Pure checked elaboration of an untrusted, fully consumed proof candidate.
use lojban_proof::{check, Error, Rule, Term, Type, MAX_NODES};
use std::str::SplitAsciiWhitespace;

pub const BYTES: usize = 4096;
const DEPTH: usize = 64;

#[derive(Default)]
struct Builder {
    types: Vec<Type>,
    terms: Vec<Term>,
    locals: Vec<usize>,
}

type Tokens<'a> = SplitAsciiWhitespace<'a>;
type Result<T> = std::result::Result<T, Error>;

impl Builder {
    fn add(&mut self, ty: Type) -> Result<usize> {
        if self.types.len() >= MAX_NODES {
            return Err(Error::Limit);
        }
        self.types.push(ty);
        Ok(self.types.len() - 1)
    }

    fn formula(&mut self, tokens: &mut Tokens, depth: usize) -> Result<usize> {
        if depth >= DEPTH {
            return Err(Error::Limit);
        }
        let ty = match tokens.next() {
            Some("P") => Type::Atom(0),
            Some("Q") => Type::Atom(1),
            Some("R") => Type::Atom(2),
            Some("imp") => Type::Arrow(
                self.formula(tokens, depth + 1)?,
                self.formula(tokens, depth + 1)?,
            ),
            _ => return Err(Error::Malformed),
        };
        self.add(ty)
    }

    fn term(&mut self, tokens: &mut Tokens, depth: usize) -> Result<usize> {
        if depth >= DEPTH {
            return Err(Error::Limit);
        }
        let (ty, rule) = match tokens.next() {
            Some("lam") => {
                let domain = self.formula(tokens, 0)?;
                self.locals.push(domain);
                let body = self.term(tokens, depth + 1)?;
                self.locals.pop();
                let codomain = self.terms[body].ty;
                (self.add(Type::Arrow(domain, codomain))?, Rule::Intro(body))
            }
            Some("app") => {
                let f = self.term(tokens, depth + 1)?;
                let x = self.term(tokens, depth + 1)?;
                let Type::Arrow(_, result) = self.types[self.terms[f].ty] else {
                    return Err(Error::TypeMismatch);
                };
                // Domain compatibility is established by the kernel below.
                (result, Rule::Apply(f, x))
            }
            Some(s) if s.bytes().all(|c| c.is_ascii_digit()) => {
                let index = s.parse::<usize>().map_err(|_| Error::Malformed)?;
                let ty = *self.locals.iter().rev().nth(index).ok_or(Error::Unbound)?;
                (ty, Rule::Hyp(index))
            }
            _ => return Err(Error::Malformed),
        };
        if self.terms.len() >= MAX_NODES {
            return Err(Error::Limit);
        }
        self.terms.push(Term { ty, rule });
        Ok(self.terms.len() - 1)
    }
}

/// The caller supplies the requested theorem independently of model output.
pub fn verify(statement: &str, candidate: &str) -> Result<()> {
    if statement.len() > BYTES || candidate.len() > BYTES {
        return Err(Error::Limit);
    }
    let mut b = Builder::default();
    let mut goal_tokens = statement.split_ascii_whitespace();
    let goal = b.formula(&mut goal_tokens, 0)?;
    let mut proof_tokens = candidate.split_ascii_whitespace();
    let root = b.term(&mut proof_tokens, 0)?;
    if goal_tokens.next().is_some() || proof_tokens.next().is_some() {
        return Err(Error::Malformed);
    }
    check(&b.types, &b.terms, goal, root)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_goal_substitution_and_bad_argument() {
        assert_eq!(verify("imp P P", "lam P 0"), Ok(()));
        assert_eq!(verify("imp P Q", "lam P 0"), Err(Error::TypeMismatch));
        assert_eq!(
            verify("imp P Q", "lam P app lam Q 0 0"),
            Err(Error::TypeMismatch)
        );
    }

    #[test]
    fn full_consumption_and_limits() {
        for bad in [
            "lam P 0 sorry",
            "lam P 0\n#eval",
            "lam P",
            "lam P 1",
            "lam P 18446744073709551615",
            "lam P 0\0",
        ] {
            assert!(verify("imp P P", bad).is_err());
        }
        assert_eq!(verify("imp P P extra", "lam P 0"), Err(Error::Malformed));
        assert_eq!(verify("P", &"lam P ".repeat(64)), Err(Error::Limit));
        assert_eq!(verify("P", &" ".repeat(BYTES + 1)), Err(Error::Limit));
    }
}
