//! Experimental bounded, untrusted proof search for the implication-only core.
//! Returned witnesses are independently checked by the existing core.
use crate::{check, Error, Rule, Term, TermId, Type, TypeId, MAX_NODES};
use std::collections::BTreeMap;

const MAX_SEARCH_DEPTH: usize = 32;
const MAX_SEARCH_WORK: usize = 20_000;

#[derive(Debug, PartialEq, Eq)]
pub struct Witness {
    pub types: Vec<Type>,
    pub terms: Vec<Term>,
    pub goal: TypeId,
    pub root: TermId,
}

#[derive(Debug, PartialEq, Eq)]
pub enum SearchResult {
    Found(Witness),
    NotFound,
    Limit,
    Malformed,
    CheckerRejected(Error),
}

/// Search for a closed proof of the given goal. No negative result
/// certifies falsity or unprovability. Input references must point backwards.
pub fn prove(types: &[Type], goal: TypeId) -> SearchResult {
    if types.len() > MAX_NODES {
        return SearchResult::Limit;
    }
    if goal >= types.len() {
        return SearchResult::Malformed;
    }
    let mut canonical = Vec::with_capacity(types.len());
    let mut remap = Vec::with_capacity(types.len());
    let mut intern = BTreeMap::new();
    for (i, ty) in types.iter().copied().enumerate() {
        let key = match ty {
            Type::Atom(n) => Type::Atom(n),
            Type::Arrow(a, b) if a < i && b < i => Type::Arrow(remap[a], remap[b]),
            Type::Arrow(_, _) => return SearchResult::Malformed,
        };
        let id = *intern.entry(key).or_insert_with(|| {
            let id = canonical.len();
            canonical.push(key);
            id
        });
        remap.push(id);
    }
    let goal = remap[goal];
    // Iterative deepening: a looping branch cannot use up the whole budget
    // before a shallower proof in a later branch is tried. All rounds share
    // one work budget, so the total cost stays bounded by MAX_SEARCH_WORK.
    let mut work = MAX_SEARCH_WORK;
    for bound in 1..=MAX_SEARCH_DEPTH {
        let mut search = Search {
            types: &canonical,
            terms: Vec::new(),
            context: Vec::new(),
            work,
            bound,
            cut: false,
        };
        match search.solve(goal, 0) {
            Ok(Some(root)) => {
                let terms = search.terms;
                return match check(&canonical, &terms, goal, root) {
                    Ok(()) => SearchResult::Found(Witness {
                        types: canonical,
                        terms,
                        goal,
                        root,
                    }),
                    Err(Error::Limit) => SearchResult::Limit,
                    Err(e) => SearchResult::CheckerRejected(e),
                };
            }
            // Every branch ended below the bound, so a deeper round
            // would explore exactly the same tree.
            Ok(None) if !search.cut => return SearchResult::NotFound,
            Ok(None) => work = search.work,
            Err(()) => return SearchResult::Limit,
        }
    }
    SearchResult::Limit
}

struct Search<'a> {
    types: &'a [Type],
    terms: Vec<Term>,
    context: Vec<TypeId>,
    work: usize,
    /// Depth of this deepening round; deeper goals are cut.
    bound: usize,
    /// Whether any goal was cut at the bound in this round.
    cut: bool,
}

impl Search<'_> {
    fn tick(&mut self) -> Result<(), ()> {
        self.work = self.work.checked_sub(1).ok_or(())?;
        Ok(())
    }

    fn emit(&mut self, ty: TypeId, rule: Rule) -> Result<TermId, ()> {
        self.tick()?;
        if self.terms.len() >= MAX_NODES {
            return Err(());
        }
        let id = self.terms.len();
        self.terms.push(Term { ty, rule });
        Ok(id)
    }

    fn solve(&mut self, goal: TypeId, depth: usize) -> Result<Option<TermId>, ()> {
        self.tick()?;
        // Assumption is a cheap sound shortcut, including function types.
        for index in 0..self.context.len() {
            self.tick()?;
            if self.context[self.context.len() - 1 - index] == goal {
                return self.emit(goal, Rule::Hyp(index)).map(Some);
            }
        }
        if depth >= self.bound {
            self.cut = true;
            return Ok(None);
        }
        if let Type::Arrow(a, b) = self.types[goal] {
            let mark = self.terms.len();
            self.context.push(a);
            let result = self.solve(b, depth + 1);
            self.context.pop();
            return match result {
                Ok(Some(body)) => self.emit(goal, Rule::Intro(body)).map(Some),
                other => {
                    self.terms.truncate(mark);
                    other
                }
            };
        }

        // A normal proof of an atomic goal can apply a hypothesis to
        // a sequence of arguments. Try all such heads, newest first.
        for index in 0..self.context.len() {
            self.tick()?;
            let head = self.context[self.context.len() - 1 - index];
            let mut tail = head;
            let mut spine = Vec::new();
            while let Type::Arrow(domain, codomain) = self.types[tail] {
                self.tick()?;
                spine.push((domain, codomain));
                tail = codomain;
            }
            if tail != goal || spine.is_empty() {
                continue;
            }
            let mark = self.terms.len();
            let attempt = (|| {
                let mut term = self.emit(head, Rule::Hyp(index))?;
                for (arg, result) in spine {
                    let Some(value) = self.solve(arg, depth + 1)? else {
                        return Ok(None);
                    };
                    term = self.emit(result, Rule::Apply(term, value))?;
                }
                Ok(Some(term))
            })();
            match attempt {
                Ok(Some(term)) => return Ok(Some(term)),
                Ok(None) => self.terms.truncate(mark),
                Err(()) => return Err(()),
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn found(types: &[Type], goal: TypeId) -> Witness {
        let SearchResult::Found(w) = prove(types, goal) else {
            panic!("expected a witness");
        };
        assert_eq!(check(&w.types, &w.terms, w.goal, w.root), Ok(()));
        w
    }

    #[test]
    fn identity_and_constant() {
        let types = [
            Type::Atom(0),
            Type::Atom(1),
            Type::Arrow(0, 0),
            Type::Arrow(1, 0),
            Type::Arrow(0, 3),
        ];
        found(&types, 2);
        found(&types, 4);
        assert_eq!(prove(&types, 0), SearchResult::NotFound);
        assert_eq!(prove(&types, 3), SearchResult::NotFound);
    }

    #[test]
    fn composition_and_duplicate_types() {
        // (Q -> R) -> (P -> Q) -> P -> R
        let types = [
            Type::Atom(0),
            Type::Atom(1),
            Type::Atom(2),
            Type::Arrow(1, 2),
            Type::Arrow(0, 1),
            Type::Arrow(0, 2),
            Type::Arrow(4, 5),
            Type::Arrow(3, 6),
            Type::Atom(0),
            Type::Arrow(8, 8),
        ];
        found(&types, 7);
        found(&types, 9);
    }

    #[test]
    fn backtrack_from_unproductive_head() {
        // P -> (P -> Q) -> (R -> Q) -> Q.
        // Atomic goal Q: the newest head R -> Q fails (R unavailable);
        // then the older P -> Q succeeds using the outer P assumption.
        let types = [
            Type::Atom(0),
            Type::Atom(1),
            Type::Atom(2),
            Type::Arrow(0, 1),
            Type::Arrow(2, 1),
            Type::Arrow(4, 1),
            Type::Arrow(3, 5),
            Type::Arrow(0, 6),
        ];
        let w = found(&types, 7);
        assert_eq!(w.terms.len(), 6);
        assert!(w.terms.iter().any(|t| matches!(t.rule, Rule::Apply(_, _))));
        // No term from the rejected branch may survive.
        assert!(!w.terms.iter().any(|t| matches!(t.rule, Rule::Hyp(0))));
    }

    #[test]
    fn shallow_proof_behind_looping_head() {
        // h1 : ((P -> P) -> P -> P) -> P, h2 : P -> (P -> P) -> P -> P |- P.
        // The newest head h2 needs P again as its first argument and
        // loops; h1 (fun f => f) is a short proof. Plain depth-first
        // search used to exhaust its budget on h2 before trying h1.
        let types = [
            Type::Atom(1),
            Type::Arrow(0, 0),
            Type::Arrow(1, 1),
            Type::Arrow(2, 0),
            Type::Arrow(0, 2),
            Type::Arrow(4, 0),
            Type::Arrow(3, 5),
        ];
        found(&types, 6);
    }

    #[test]
    fn depth_cut_is_limit_not_absence() {
        // ((P -> Q) -> Q) -> Q is unprovable, but the only head loops,
        // so the search must report its cut instead of NotFound.
        let types = [
            Type::Atom(0),
            Type::Atom(1),
            Type::Arrow(0, 1),
            Type::Arrow(2, 1),
            Type::Arrow(3, 1),
        ];
        assert_eq!(prove(&types, 4), SearchResult::Limit);
    }

    #[test]
    fn classical_peirce_not_certified() {
        // ((P -> Q) -> P) -> P
        let types = [
            Type::Atom(0),
            Type::Atom(1),
            Type::Arrow(0, 1),
            Type::Arrow(2, 0),
            Type::Arrow(3, 0),
        ];
        assert!(matches!(
            prove(&types, 4),
            SearchResult::Limit | SearchResult::NotFound
        ));
    }

    #[test]
    fn malformed_and_limits() {
        assert_eq!(prove(&[], 0), SearchResult::Malformed);
        assert_eq!(prove(&[Type::Arrow(0, 0)], 0), SearchResult::Malformed);
        assert_eq!(
            prove(&vec![Type::Atom(0); MAX_NODES + 1], 0),
            SearchResult::Limit
        );
        let mut types = vec![Type::Atom(0), Type::Atom(1)];
        for i in 0..MAX_SEARCH_DEPTH {
            types.push(Type::Arrow(0, i + 1));
        }
        assert_eq!(prove(&types, types.len() - 1), SearchResult::Limit);
    }
}
