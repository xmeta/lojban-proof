//! Finite first-order countermodels (#47 phase 2). Goals are built in the
//! same shared IR shape that FLP-1 lowers to: domains, then parameters.
use lojban_proof::dependent::Expr::{self, App, Pi, Sort, Var};
use lojban_proof::finite_model::{
    encode_artifact, find, verify, verify_artifact, Error, Search, Value, MAX_SIZE,
};
use lojban_proof::shared_ir::Arena;
use Value::{Domain, Element, Relation, Truth};

struct G(Arena);
impl G {
    fn new() -> Self {
        Self(Arena::default())
    }
    fn n(&mut self, e: Expr) -> usize {
        self.0.push(e).unwrap()
    }
    fn v(&mut self, i: usize) -> usize {
        self.n(Var(i))
    }
    fn pi(&mut self, a: usize, b: usize) -> usize {
        self.n(Pi(a, b))
    }
    fn app(&mut self, f: usize, args: &[usize]) -> usize {
        args.iter().fold(f, |f, &x| self.n(App(f, x)))
    }
    fn nodes(&self) -> &[Expr] {
        self.0.nodes()
    }
}

/// forall (A : Type) (p : A -> Prop) (a b : A), p a -> p b.
/// With `same`, the consequent is p a instead (a valid goal).
fn transfer(same: bool) -> (G, usize) {
    let mut g = G::new();
    let ty = g.n(Sort(1));
    let prop = g.n(Sort(0));
    // Context [A]: p : A -> Prop.
    let a0 = g.v(0);
    let pred = g.pi(a0, prop);
    // Context [A, p]: a : A; context [A, p, a]: b : A.
    let a1 = g.v(1);
    let a2 = g.v(2);
    // Context [A, p, a, b]: p a -> p b; under the arrow, shift by one.
    let (p, x) = (g.v(2), g.v(1));
    let pa = g.app(p, &[x]);
    let (p2, y) = (g.v(3), g.v(if same { 2 } else { 1 }));
    let pb = g.app(p2, &[y]);
    let body = g.pi(pa, pb);
    let b = g.pi(a2, body);
    let a = g.pi(a1, b);
    let p = g.pi(pred, a);
    let root = g.pi(ty, p);
    (g, root)
}

#[test]
fn refutes_transfer_with_two_elements_and_accepts_identity_within_bound() {
    let (g, root) = transfer(false);
    let model = vec![Domain(2), Relation(1), Element(0), Element(1)];
    assert_eq!(
        find(g.nodes(), root, 4, 3),
        Ok(Search::RefutedWithModel(model.clone()))
    );
    assert_eq!(verify(g.nodes(), root, &model), Ok(true));
    // One element cannot separate a and b.
    assert_eq!(
        find(g.nodes(), root, 4, 1),
        Ok(Search::NoCountermodelWithinBound)
    );
    let (g, root) = transfer(true);
    assert_eq!(
        find(g.nodes(), root, 4, 3),
        Ok(Search::NoCountermodelWithinBound)
    );
}

#[test]
fn evaluator_matches_direct_semantics_on_every_small_model() {
    let (g, root) = transfer(false);
    for n in 1..=3u8 {
        for cells in 0..1u64 << n {
            for a in 0..n {
                for b in 0..n {
                    let p = |x: u8| cells >> x & 1 == 1;
                    let expected = p(a) && !p(b);
                    let model = [Domain(n), Relation(cells), Element(a), Element(b)];
                    assert_eq!(verify(g.nodes(), root, &model), Ok(expected), "{model:?}");
                }
            }
        }
    }
}

/// forall (A : Type) (r : A -> A -> Prop), (forall x, r x x) -> forall x y, r x y.
fn reflexive_total() -> (G, usize) {
    let mut g = G::new();
    let ty = g.n(Sort(1));
    let prop = g.n(Sort(0));
    // Context [A]: A -> A -> Prop; the inner A is under one binder.
    let a0 = g.v(0);
    let a1 = g.v(1);
    let rel_tail = g.pi(a1, prop);
    let rel = g.pi(a0, rel_tail);
    // Context [A, r]: forall x : A, r x x.
    let d = g.v(1);
    let (r, x) = (g.v(1), g.v(0));
    let rxx = g.app(r, &[x, x]);
    let refl = g.pi(d, rxx);
    // Context [A, r, h]: forall x y : A, r x y.
    let dx = g.v(2);
    let dy = g.v(3);
    let (r2, x2, y2) = (g.v(3), g.v(1), g.v(0));
    let rxy = g.app(r2, &[x2, y2]);
    let all_y = g.pi(dy, rxy);
    let all = g.pi(dx, all_y);
    let body = g.pi(refl, all);
    let r = g.pi(rel, body);
    let root = g.pi(ty, r);
    (g, root)
}

#[test]
fn binary_relation_and_body_quantifiers() {
    let (g, root) = reflexive_total();
    // Size 2: the identity relation (cells 0 and 3) is the first refutation.
    assert_eq!(
        find(g.nodes(), root, 2, 2),
        Ok(Search::RefutedWithModel(vec![Domain(2), Relation(0b1001)]))
    );
    assert_eq!(
        verify(g.nodes(), root, &[Domain(2), Relation(0b1111)]),
        Ok(false)
    );
    assert_eq!(
        verify(g.nodes(), root, &[Domain(1), Relation(1)]),
        Ok(false)
    );
    // Leaving r unbound quantifies over every relation in the body.
    assert_eq!(verify(g.nodes(), root, &[Domain(2)]), Ok(true));
}

#[test]
fn propositions_classical_values_and_peirce_has_no_countermodel() {
    // forall P Q : Prop, P -> Q.
    let mut g = G::new();
    let prop = g.n(Sort(0));
    let p = g.v(1);
    let q = g.v(1);
    let imp = g.pi(p, q);
    let inner = g.pi(prop, imp);
    let root = g.pi(prop, inner);
    assert_eq!(
        find(g.nodes(), root, 2, 1),
        Ok(Search::RefutedWithModel(vec![Truth(true), Truth(false)]))
    );
    // Peirce: forall P Q : Prop, ((P -> Q) -> P) -> P.
    let mut g = G::new();
    let prop = g.n(Sort(0));
    let (p, q) = (g.v(1), g.v(1));
    let pq = g.pi(p, q);
    let p1 = g.v(2);
    let pqp = g.pi(pq, p1);
    let p2 = g.v(2);
    let body = g.pi(pqp, p2);
    let inner = g.pi(prop, body);
    let root = g.pi(prop, inner);
    assert_eq!(
        find(g.nodes(), root, 2, 1),
        Ok(Search::NoCountermodelWithinBound)
    );
}

#[test]
fn rejects_ill_fitting_models_and_non_propositions() {
    let (g, root) = transfer(false);
    let nodes = g.nodes();
    for model in [
        vec![Domain(0), Relation(0), Element(0), Element(0)],
        vec![Domain(MAX_SIZE + 1), Relation(0), Element(0), Element(0)],
        vec![Domain(2), Relation(0b100), Element(0), Element(1)],
        vec![Domain(2), Relation(1), Element(2), Element(1)],
        vec![Domain(2), Element(0), Element(0), Element(1)],
        vec![Truth(true), Relation(1), Element(0), Element(1)],
    ] {
        assert_eq!(
            verify(nodes, root, &model),
            Err(Error::InvalidModel),
            "{model:?}"
        );
    }
    // Binding the implication's proof is not a model parameter.
    let five = [Domain(2), Relation(1), Element(0), Element(1), Truth(true)];
    assert_eq!(verify(nodes, root, &five), Err(Error::Unsupported));
    // A domain left unbound would quantify over all finite sets.
    assert_eq!(verify(nodes, root, &[]), Err(Error::Unsupported));
    // A -> Prop under a domain is a type, not a proposition.
    let mut g = G::new();
    let ty = g.n(Sort(1));
    let prop = g.n(Sort(0));
    let a = g.v(0);
    let pred = g.pi(a, prop);
    let root = g.pi(ty, pred);
    assert_eq!(
        verify(g.nodes(), root, &[Domain(1)]),
        Err(Error::InvalidGoal)
    );
    assert_eq!(find(g.nodes(), root, 1, 1), Err(Error::InvalidGoal));
    // An ill-typed application.
    let mut g = G::new();
    let prop = g.n(Sort(0));
    let p = g.v(0);
    let bad = g.app(p, &[p]);
    let root = g.pi(prop, bad);
    assert_eq!(
        verify(g.nodes(), root, &[Truth(true)]),
        Err(Error::InvalidGoal)
    );
}

#[test]
fn artifact_round_trip_and_tampering() {
    let (g, root) = transfer(false);
    let model = vec![Domain(2), Relation(1), Element(0), Element(1)];
    let bytes = encode_artifact(g.nodes(), root, &model).unwrap();
    assert_eq!(&bytes[..8], b"LPFOM001");
    assert_eq!(verify_artifact(g.nodes(), root, &bytes), Ok(model.clone()));
    // A non-countermodel is never encoded.
    let holds = [Domain(2), Relation(1), Element(0), Element(0)];
    assert_eq!(
        encode_artifact(g.nodes(), root, &holds),
        Err(Error::InvalidModel)
    );
    for len in 0..bytes.len() {
        assert!(
            verify_artifact(g.nodes(), root, &bytes[..len]).is_err(),
            "{len}"
        );
    }
    let mut long = bytes.clone();
    long.push(0);
    assert!(verify_artifact(g.nodes(), root, &long).is_err());
    // Making b equal to a turns the model into a non-countermodel.
    let mut same = bytes.clone();
    let last = same.len() - 8;
    same[last] = 0;
    assert_eq!(
        verify_artifact(g.nodes(), root, &same),
        Err(Error::InvalidModel)
    );
    for i in 0..bytes.len() {
        let mut flipped = bytes.clone();
        flipped[i] ^= 0x80;
        assert!(verify_artifact(g.nodes(), root, &flipped).is_err(), "{i}");
    }
    // The same model bytes do not transfer to the valid goal.
    let (valid, valid_root) = transfer(true);
    assert!(verify_artifact(valid.nodes(), valid_root, &bytes).is_err());
}

#[test]
fn unused_parameters_are_fixed_instead_of_enumerated() {
    // forall (A : Type) (r : A -> A -> Prop) (P : Prop), P. With size 8 the
    // unused relation alone would need 2^64 candidates.
    let mut g = G::new();
    let ty = g.n(Sort(1));
    let prop = g.n(Sort(0));
    let a0 = g.v(0);
    let a1 = g.v(1);
    let tail = g.pi(a1, prop);
    let rel = g.pi(a0, tail);
    let p = g.v(0);
    let body = g.pi(prop, p);
    let r = g.pi(rel, body);
    let root = g.pi(ty, r);
    assert_eq!(
        find(g.nodes(), root, 3, MAX_SIZE),
        Ok(Search::RefutedWithModel(vec![
            Domain(1),
            Relation(0),
            Truth(false)
        ]))
    );
    // Leaving r to the body at size 8 quantifies over 2^64 relations.
    assert_eq!(
        verify(g.nodes(), root, &[Domain(MAX_SIZE)]),
        Err(Error::Limit)
    );
}

#[test]
fn unsupported_nodes_in_unvisited_branches_are_rejected_before_evaluation() {
    // forall P Q : Prop, (P -> (forall A : Type, Q)) -> Q. With P false the
    // evaluator would never visit the quantifier over all domains.
    let nodes = [
        Sort(0),
        Sort(1),
        Var(1),
        Var(2),
        Pi(1, 3),
        Pi(2, 4),
        Pi(5, 2),
        Pi(0, 6),
        Pi(0, 7),
    ];
    let model = [Truth(false), Truth(false)];
    assert_eq!(verify(&nodes, 8, &model), Err(Error::Unsupported));
    assert_eq!(find(&nodes, 8, 2, 2), Err(Error::Unsupported));
    assert_eq!(encode_artifact(&nodes, 8, &model), Err(Error::Unsupported));
    // A hand-built artifact for the same goal is rejected as well.
    let (g, root) = transfer(false);
    let mut bytes = encode_artifact(
        g.nodes(),
        root,
        &[Domain(2), Relation(1), Element(0), Element(1)],
    )
    .unwrap();
    bytes.truncate(8);
    bytes.extend((nodes.len() as u32).to_le_bytes());
    bytes.extend(8u32.to_le_bytes());
    for n in nodes {
        let (tag, a, b) = match n {
            Sort(l) => (0u8, l, 0),
            Var(i) => (1, i as u32, 0),
            Pi(a, b) => (3, a as u32, b as u32),
            _ => unreachable!(),
        };
        bytes.push(tag);
        bytes.extend(a.to_le_bytes());
        bytes.extend(b.to_le_bytes());
    }
    bytes.extend(2u32.to_le_bytes());
    for _ in 0..2 {
        bytes.push(3);
        bytes.extend(0u64.to_le_bytes());
    }
    assert_eq!(verify_artifact(&nodes, 8, &bytes), Err(Error::Unsupported));
    // The same hidden node under a false universal instance: forall (A :
    // Type) (p : A -> Prop), (forall x : A, p x -> forall B : Type, p x) is
    // rejected even though p empty makes every instance vacuous.
    let mut g = G::new();
    let ty = g.n(Sort(1));
    let prop = g.n(Sort(0));
    let a0 = g.v(0);
    let pred = g.pi(a0, prop);
    let d = g.v(1);
    let (p, x) = (g.v(1), g.v(0));
    let px = g.app(p, &[x]);
    let (p2, x2) = (g.v(3), g.v(2));
    let px2 = g.app(p2, &[x2]);
    let all_types = g.pi(ty, px2);
    let imp = g.pi(px, all_types);
    let body = g.pi(d, imp);
    let p = g.pi(pred, body);
    let root = g.pi(ty, p);
    assert_eq!(
        verify(g.nodes(), root, &[Domain(1), Relation(0)]),
        Err(Error::Unsupported)
    );
    assert_eq!(find(g.nodes(), root, 2, 2), Err(Error::Unsupported));
}
