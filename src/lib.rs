//! Experimental checker for closed, explicitly typed implicational proofs.
//! No PEG integration, axioms, or Lean compatibility yet.
#![forbid(unsafe_code)]

pub mod search;

use std::collections::BTreeMap;

pub mod certificate;
pub mod countermodel;
pub mod dependent;
pub mod finite_model;
pub mod inductive;
pub mod library;
pub mod polymorphic;
pub mod shared_ir;
pub mod structural;
pub mod trust;
pub mod universe;

pub const MAX_NODES: usize = 4096;
pub const MAX_DEPTH: usize = 128;
pub const MAX_STEPS: usize = 100_000;

pub type TypeId = usize;
pub type TermId = usize;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Type {
    Atom(u32),
    Arrow(TypeId, TypeId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rule {
    Hyp(usize),
    Intro(TermId),
    Apply(TermId, TermId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Term {
    pub ty: TypeId,
    pub rule: Rule,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Malformed,
    Unbound,
    TypeMismatch,
    Limit,
}

/// Check a closed proof of goal. IDs are local to this invocation.
/// All references in the arenas must point backwards; sharing does not
/// authorize reuse of a proof checked in a different binder context.
pub fn check(types: &[Type], terms: &[Term], goal: TypeId, root: TermId) -> Result<(), Error> {
    if types.len() > MAX_NODES || terms.len() > MAX_NODES {
        return Err(Error::Limit);
    }
    if goal >= types.len() || root >= terms.len() {
        return Err(Error::Malformed);
    }
    // Canonicalize structural types without expanding shared DAGs.
    let mut intern = BTreeMap::new();
    let mut canonical = Vec::with_capacity(types.len());
    for (i, ty) in types.iter().copied().enumerate() {
        let key = match ty {
            Type::Atom(a) => Type::Atom(a),
            Type::Arrow(a, b) if a < i && b < i => Type::Arrow(canonical[a], canonical[b]),
            Type::Arrow(_, _) => return Err(Error::Malformed),
        };
        let next = intern.len();
        canonical.push(*intern.entry(key).or_insert(next));
    }
    for (i, t) in terms.iter().enumerate() {
        if t.ty >= types.len() {
            return Err(Error::Malformed);
        }
        match t.rule {
            Rule::Intro(body) if body >= i => return Err(Error::Malformed),
            Rule::Apply(f, a) if f >= i || a >= i => return Err(Error::Malformed),
            _ => {}
        }
    }
    if canonical[goal] != canonical[terms[root].ty] {
        return Err(Error::TypeMismatch);
    }
    Checker {
        types,
        terms,
        canonical: &canonical,
        context: Vec::new(),
        steps: MAX_STEPS,
    }
    .visit(root, 0)
}

struct Checker<'a> {
    types: &'a [Type],
    terms: &'a [Term],
    canonical: &'a [usize],
    context: Vec<TypeId>,
    steps: usize,
}

impl Checker<'_> {
    fn equal(&self, a: TypeId, b: TypeId) -> bool {
        self.canonical[a] == self.canonical[b]
    }

    fn visit(&mut self, id: TermId, depth: usize) -> Result<(), Error> {
        if depth >= MAX_DEPTH || self.steps == 0 {
            return Err(Error::Limit);
        }
        self.steps -= 1;
        let t = self.terms[id];
        match t.rule {
            Rule::Hyp(index) => {
                let pos = self
                    .context
                    .len()
                    .checked_sub(index)
                    .and_then(|n| n.checked_sub(1))
                    .ok_or(Error::Unbound)?;
                if !self.equal(t.ty, self.context[pos]) {
                    return Err(Error::TypeMismatch);
                }
                Ok(())
            }
            Rule::Intro(body) => {
                let Type::Arrow(domain, codomain) = self.types[t.ty] else {
                    return Err(Error::TypeMismatch);
                };
                if !self.equal(codomain, self.terms[body].ty) {
                    return Err(Error::TypeMismatch);
                }
                self.context.push(domain);
                let result = self.visit(body, depth + 1);
                self.context.pop();
                result
            }
            Rule::Apply(f, a) => {
                let Type::Arrow(domain, codomain) = self.types[self.terms[f].ty] else {
                    return Err(Error::TypeMismatch);
                };
                if !self.equal(domain, self.terms[a].ty) || !self.equal(codomain, t.ty) {
                    return Err(Error::TypeMismatch);
                }
                self.visit(f, depth + 1)?;
                self.visit(a, depth + 1)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn t(ty: usize, rule: Rule) -> Term {
        Term { ty, rule }
    }

    #[test]
    fn identity() {
        let types = [Type::Atom(0), Type::Arrow(0, 0)];
        let terms = [t(0, Rule::Hyp(0)), t(1, Rule::Intro(0))];
        assert_eq!(check(&types, &terms, 1, 1), Ok(()));
        assert_eq!(check(&types, &terms, 0, 1), Err(Error::TypeMismatch));
        assert_eq!(check(&types, &terms, 0, 0), Err(Error::Unbound));
    }

    #[test]
    fn modus_ponens() {
        // (P -> Q) -> P -> Q
        let types = [
            Type::Atom(0),
            Type::Atom(1),
            Type::Arrow(0, 1),
            Type::Arrow(2, 2),
        ];
        let terms = [
            t(2, Rule::Hyp(1)),
            t(0, Rule::Hyp(0)),
            t(1, Rule::Apply(0, 1)),
            t(2, Rule::Intro(2)),
            t(3, Rule::Intro(3)),
        ];
        assert_eq!(check(&types, &terms, 3, 4), Ok(()));
        let mut wrong = terms;
        wrong[0].rule = Rule::Hyp(0);
        assert_eq!(check(&types, &wrong, 3, 4), Err(Error::TypeMismatch));
    }

    #[test]
    fn reject_false_implication() {
        let types = [Type::Atom(0), Type::Atom(1), Type::Arrow(0, 1)];
        let terms = [t(1, Rule::Hyp(0)), t(2, Rule::Intro(0))];
        assert_eq!(check(&types, &terms, 2, 1), Err(Error::TypeMismatch));
    }

    #[test]
    fn structural_equality() {
        let types = [
            Type::Atom(0),
            Type::Atom(0),
            Type::Arrow(0, 1),
            Type::Arrow(1, 0),
        ];
        let terms = [t(1, Rule::Hyp(0)), t(2, Rule::Intro(0))];
        assert_eq!(check(&types, &terms, 3, 1), Ok(()));
    }

    #[test]
    fn malformed_arenas() {
        assert_eq!(
            check(&[Type::Arrow(0, 0)], &[t(0, Rule::Hyp(0))], 0, 0),
            Err(Error::Malformed)
        );
        let types = [Type::Atom(0)];
        assert_eq!(
            check(&types, &[t(0, Rule::Intro(0))], 0, 0),
            Err(Error::Malformed)
        );
        assert_eq!(
            check(&types, &[t(1, Rule::Hyp(0))], 0, 0),
            Err(Error::Malformed)
        );
        assert_eq!(check(&types, &[], 0, 0), Err(Error::Malformed));
    }

    #[test]
    fn invalid_binder_index() {
        let types = [Type::Atom(0), Type::Arrow(0, 0)];
        let terms = [t(0, Rule::Hyp(usize::MAX)), t(1, Rule::Intro(0))];
        assert_eq!(check(&types, &terms, 1, 1), Err(Error::Unbound));
    }

    #[test]
    fn context_sensitive_shared_term() {
        // Hyp(0): P is valid under P but invalid under Q.
        // f: (P -> P) -> (Q -> P) -> P; check the valid lambda first.
        let types = [
            Type::Atom(0),
            Type::Atom(1),
            Type::Arrow(0, 0),
            Type::Arrow(1, 0),
            Type::Arrow(3, 0),
            Type::Arrow(2, 4),
            Type::Arrow(5, 0),
        ];
        let terms = [
            t(0, Rule::Hyp(0)),
            t(2, Rule::Intro(0)),
            t(3, Rule::Intro(0)),
            t(5, Rule::Hyp(0)),
            t(4, Rule::Apply(3, 1)),
            t(0, Rule::Apply(4, 2)),
            t(6, Rule::Intro(5)),
        ];
        assert_eq!(check(&types, &terms, 6, 6), Err(Error::TypeMismatch));
    }

    #[test]
    fn shared_dag_work_limit() {
        // f: P -> P -> P, x: P. Repeated application doubles the
        // unfolded proof size without increasing the arena exponentially.
        let types = [
            Type::Atom(0),
            Type::Arrow(0, 0),
            Type::Arrow(0, 1),
            Type::Arrow(2, 1),
        ];
        let mut terms = vec![t(0, Rule::Hyp(0)), t(2, Rule::Hyp(1))];
        let mut x = 0;
        for _ in 0..17 {
            let f = terms.len();
            terms.push(t(1, Rule::Apply(1, x)));
            let next = terms.len();
            terms.push(t(0, Rule::Apply(f, x)));
            x = next;
        }
        let inner = terms.len();
        terms.push(t(1, Rule::Intro(x)));
        let root = terms.len();
        terms.push(t(3, Rule::Intro(inner)));
        assert_eq!(check(&types, &terms, 3, root), Err(Error::Limit));
    }

    #[test]
    fn depth_and_arena_limits() {
        let mut types = vec![Type::Atom(0)];
        let mut terms = vec![t(0, Rule::Hyp(0))];
        for i in 1..=MAX_DEPTH {
            types.push(Type::Arrow(0, i - 1));
            terms.push(t(i, Rule::Intro(i - 1)));
        }
        assert_eq!(
            check(&types, &terms, MAX_DEPTH, MAX_DEPTH),
            Err(Error::Limit)
        );
        assert_eq!(
            check(&vec![Type::Atom(0); MAX_NODES + 1], &[], 0, 0),
            Err(Error::Limit)
        );
    }

    #[test]
    fn exact_depth_and_arena_bounds() {
        let mut types = vec![Type::Atom(0)];
        let mut terms = vec![t(0, Rule::Hyp(0))];
        for i in 1..=MAX_DEPTH {
            types.push(Type::Arrow(0, i - 1));
            terms.push(t(i, Rule::Intro(i - 1)));
        }
        assert_eq!(check(&types, &terms, MAX_DEPTH - 1, MAX_DEPTH - 1), Ok(()));
        assert_eq!(
            check(&types, &terms, MAX_DEPTH, MAX_DEPTH),
            Err(Error::Limit)
        );
        let mut types = vec![Type::Atom(0), Type::Arrow(0, 0)];
        let mut terms = vec![t(0, Rule::Hyp(0)), t(1, Rule::Intro(0))];
        types.resize(MAX_NODES, Type::Atom(0));
        terms.resize(MAX_NODES, t(0, Rule::Hyp(0)));
        assert_eq!(check(&types, &terms, 1, 1), Ok(()));
        types.push(Type::Atom(0));
        assert_eq!(check(&types, &terms, 1, 1), Err(Error::Limit));
        types.pop();
        terms.push(t(0, Rule::Hyp(0)));
        assert_eq!(check(&types, &terms, 1, 1), Err(Error::Limit));
    }

    #[test]
    fn unused_invalid_nodes() {
        let types = [Type::Atom(0), Type::Arrow(0, 0)];
        let mut terms = vec![t(0, Rule::Hyp(0)), t(1, Rule::Intro(0))];
        terms.push(t(2, Rule::Hyp(0)));
        assert_eq!(check(&types, &terms, 1, 1), Err(Error::Malformed));
        terms[2] = t(0, Rule::Apply(0, 2));
        assert_eq!(check(&types, &terms, 1, 1), Err(Error::Malformed));
        terms.pop();
        assert_eq!(
            check(&[types[0], types[1], Type::Arrow(2, 0)], &terms, 1, 1),
            Err(Error::Malformed)
        );
    }

    #[test]
    fn exact_work_budget() {
        // Under f : P -> P -> P, x : P, each binary application
        // costs three visits plus its two arguments. A leaf costs one.
        // A full tree with n leaves costs 4*n-3.
        // Build the tree by halving n, using sharing for equal subtrees.
        fn tree(n: usize, terms: &mut Vec<Term>, leaf: usize, f: usize) -> usize {
            if n == 1 {
                return leaf;
            }
            let a = tree(n / 2, terms, leaf, f);
            let b = if n.is_multiple_of(2) {
                a
            } else {
                tree(n - n / 2, terms, leaf, f)
            };
            let partial = terms.len();
            terms.push(t(1, Rule::Apply(f, a)));
            let id = terms.len();
            terms.push(t(0, Rule::Apply(partial, b)));
            id
        }
        // Three binders f,g,x; g : P -> P. Cost 4*n-3 + 3.
        // n=25000 gives exactly 100000, then one outer binder gives +1.
        let types = [
            Type::Atom(0),
            Type::Arrow(0, 0),
            Type::Arrow(0, 1),
            Type::Arrow(1, 1),
            Type::Arrow(2, 3),
        ];
        let mut terms = vec![t(0, Rule::Hyp(0)), t(2, Rule::Hyp(2)), t(1, Rule::Hyp(1))];
        let body = tree(25_000, &mut terms, 0, 1);
        fn close(terms: &mut Vec<Term>, body: usize) -> usize {
            let x = terms.len();
            terms.push(t(1, Rule::Intro(body)));
            let g = terms.len();
            terms.push(t(3, Rule::Intro(x)));
            let f = terms.len();
            terms.push(t(4, Rule::Intro(g)));
            f
        }
        let root = close(&mut terms, body);
        assert!(terms.len() < MAX_NODES);
        assert_eq!(check(&types, &terms, 4, root), Ok(()));
        // One extra binder visit is sufficient to reach MAX_STEPS + 1.
        // Shift indices by placing the new binder outside all existing binders.
        let mut types = types.to_vec();
        types.push(Type::Arrow(0, 4));
        let outer = terms.len();
        terms.push(t(5, Rule::Intro(root)));
        assert_eq!(check(&types, &terms, 5, outer), Err(Error::Limit));
    }
}
