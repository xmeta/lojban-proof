use lojban_proof::{
    certificate,
    dependent::{self, Declaration, Definition, Error, Expr::*},
    finite_model, library, shared_ir, trust,
};

fn def(ty: usize, value: usize) -> Definition {
    Definition { ty, value }
}

#[derive(Default)]
struct Arena(Vec<dependent::Expr>);
impl Arena {
    fn n(&mut self, e: dependent::Expr) -> usize {
        let i = self.0.len();
        self.0.push(e);
        i
    }
    fn close(&mut self, domains: &[usize], goal: usize, value: usize) -> Definition {
        let (mut ty, mut value) = (goal, value);
        for &domain in domains.iter().rev() {
            ty = self.n(Pi(domain, ty));
            value = self.n(Lam(domain, value));
        }
        def(ty, value)
    }
}

#[test]
fn derives_symmetry_and_transitivity_without_postulates() {
    let mut a = Arena::default();
    let ty = a.n(Sort(1));
    let v0 = a.n(Var(0));
    let v1 = a.n(Var(1));
    let v2 = a.n(Var(2));
    let v3 = a.n(Var(3));
    let v4 = a.n(Var(4));
    let v5 = a.n(Var(5));
    // A, x, y, p : x=y. motive z := z=x, base refl x.
    let p = a.n(Eq(v1, v0));
    let goal = a.n(Eq(v1, v2));
    let family = a.n(Eq(v0, v3));
    let motive = a.n(Lam(v3, family));
    let base = a.n(Refl(v2));
    let witness = a.n(Transport(motive, base, v0));
    let sym = a.close(&[ty, v0, v1, p], goal, witness);
    assert_eq!(dependent::check_classified(&a.0, &[sym]), Ok(vec![0]));

    // A, x, y, z, p : x=y, q : y=z. motive w := x=w.
    let p = a.n(Eq(v2, v1));
    let q = a.n(Eq(v2, v1));
    let goal = a.n(Eq(v4, v2));
    let family = a.n(Eq(v5, v0));
    let motive = a.n(Lam(v5, family));
    let witness = a.n(Transport(motive, v1, v0));
    let trans = a.close(&[ty, v0, v1, v2, p, q], goal, witness);
    assert_eq!(
        dependent::check_classified(&a.0, &[sym, trans]),
        Ok(vec![0, 0])
    );
    assert!(trust::audit(
        &a.0,
        &[Declaration::Definition(sym), Declaration::Definition(trans)]
    )
    .unwrap()
    .is_closed(1)
    .unwrap());
}

#[test]
fn transport_refl_reduces_and_respects_substitution() {
    let mut a = Arena::default();
    let prop = a.n(Sort(0));
    let v0 = a.n(Var(0));
    let q = a.n(Pi(prop, v0));
    let e = a.n(Eq(q, q));
    let p = a.n(Refl(q));
    let global = a.n(Global(0));
    // A constant type family Prop -> Type, value q : Prop.
    let m = a.n(Lam(prop, prop));
    let t = a.n(Transport(m, q, global));
    let goal = a.n(Eq(t, q));
    let proof = a.n(Refl(q));
    assert_eq!(
        dependent::check(&a.0, &[def(e, p), def(goal, proof)]),
        Ok(())
    );
    // Beta substitution under Transport: ((fun x : Prop => transport
    // (fun _ => Prop) x (refl x)) q) converts to q.
    let refl = a.n(Refl(v0));
    let t = a.n(Transport(m, v0, refl));
    let f = a.n(Lam(prop, t));
    let app = a.n(App(f, q));
    let goal = a.n(Eq(app, q));
    assert_eq!(dependent::check(&a.0, &[def(goal, proof)]), Ok(()));
}

#[test]
fn type_family_and_base_must_match_checked_equality() {
    let mut a = Arena::default();
    let prop = a.n(Sort(0));
    let ty = a.n(Sort(1));
    let v0 = a.n(Var(0));
    let q = a.n(Pi(prop, v0));
    let r = a.n(Refl(q));
    let motive = a.n(Lam(prop, prop));
    let good = a.n(Transport(motive, q, r));
    assert_eq!(dependent::check(&a.0, &[def(prop, good)]), Ok(()));
    let wrong_motive = a.n(Lam(ty, prop));
    let bad = a.n(Transport(wrong_motive, q, r));
    assert_eq!(
        dependent::check(&a.0, &[def(prop, bad)]),
        Err(Error::Mismatch)
    );
    let wrong_family = a.n(Lam(prop, v0)); // Prop -> Prop, actually a type family!
    let wrong_base = a.n(Transport(wrong_family, q, r)); // q : Prop, not q
    assert_eq!(
        dependent::check(&a.0, &[def(prop, wrong_base)]),
        Err(Error::Mismatch)
    );
    let non_family = a.n(Lam(prop, r)); // returns a proof rather than a type
    let bad = a.n(Transport(non_family, q, r));
    assert_eq!(
        dependent::check(&a.0, &[def(prop, bad)]),
        Err(Error::ExpectedSort)
    );
    let bad = a.n(Transport(motive, q, q)); // q itself is not an equality proof
    assert_eq!(
        dependent::check(&a.0, &[def(prop, bad)]),
        Err(Error::Mismatch)
    );
    let bad = a.n(Transport(q, q, r)); // not a function
    assert_eq!(
        dependent::check(&a.0, &[def(prop, bad)]),
        Err(Error::ExpectedFunction)
    );
    let bad = a.n(Transport(motive, ty, r));
    assert_eq!(
        dependent::check(&a.0, &[def(prop, bad)]),
        Err(Error::Mismatch)
    );
    for e in [Transport(0, 0, 0), Transport(usize::MAX, 0, 0)] {
        assert_eq!(dependent::check(&[e], &[]), Err(Error::Malformed));
        assert_eq!(
            shared_ir::Arena::default().push(e),
            Err(shared_ir::Error::Malformed)
        );
    }
}

#[test]
fn opaque_equality_is_not_erased_and_trust_tracks_every_child() {
    let mut a = Arena::default();
    let prop = a.n(Sort(0));
    let v0 = a.n(Var(0));
    let q = a.n(Pi(prop, v0));
    let e = a.n(Eq(q, q));
    let p = a.n(Global(1));
    let motive = a.n(Lam(prop, prop));
    let t = a.n(Transport(motive, q, p));
    let eq = a.n(Eq(t, q));
    let proof = a.n(Refl(q));
    let ds = [
        Declaration::Postulate { ty: prop },
        Declaration::Postulate { ty: e },
        Declaration::Definition(def(prop, t)),
    ];
    assert_eq!(dependent::check_declarations(&a.0, &ds), Ok(vec![1, 0, 1]));
    let report = trust::audit(&a.0, &ds).unwrap();
    assert_eq!(report.entries()[2].direct, vec![1]);
    assert_eq!(report.entries()[2].assumptions, vec![1]);
    let rem = trust::remove(&a.0, &ds, 0).unwrap();
    assert_eq!(rem.report.entries()[1].assumptions, vec![0]);
    assert!(rem.nodes.iter().any(|x| matches!(x, Transport(..))));
    assert_eq!(trust::remove(&a.0, &ds, 1).unwrap().declarations.len(), 1);
    let mut bad = ds.to_vec();
    bad.push(Declaration::Definition(def(eq, proof)));
    // An opaque equality proof does not reduce even with same endpoints.
    assert_eq!(
        dependent::check_declarations(&a.0, &bad),
        Err(Error::Mismatch)
    );
}

#[test]
fn legacy_formats_reject_transport_without_new_tags() {
    let mut a = Arena::default();
    let prop = a.n(Sort(0));
    let v0 = a.n(Var(0));
    let q = a.n(Pi(prop, v0));
    let r = a.n(Refl(q));
    let m = a.n(Lam(prop, prop));
    let t = a.n(Transport(m, q, r));
    let ds = [def(prop, t)];
    assert_eq!(dependent::check(&a.0, &ds), Ok(()));
    assert_eq!(
        certificate::encode(&a.0, &ds),
        Err(certificate::Error::Malformed)
    );
    let m = library::Module {
        name: "transport".into(),
        version: 1,
        imports: vec![],
        symbols: vec![],
        nodes: a.0.clone(),
        items: vec![library::Item {
            name: "q".into(),
            public: true,
            declaration: Declaration::Definition(ds[0]),
        }],
    };
    assert_eq!(library::encode(&m), Err(library::Error::Malformed));
    assert!(matches!(
        finite_model::find(&a.0, t, 0, 2),
        Err(finite_model::Error::Unsupported)
    ));
}

#[test]
fn transport_arbitrary_type_family_checks_direction_and_target() {
    let mut a = Arena::default();
    let ty = a.n(Sort(1));
    let v0 = a.n(Var(0));
    let v1 = a.n(Var(1));
    let v2 = a.n(Var(2));
    let v3 = a.n(Var(3));
    let v4 = a.n(Var(4));
    // A : Type, m : A -> Type, x y : A, p : x=y, h : m x.
    let family = a.n(Pi(v0, ty));
    let p = a.n(Eq(v1, v0));
    let hx = a.n(App(v3, v2));
    let hy = a.n(App(v3, v1));
    let goal = a.n(App(v4, v2));
    let wrong_target = a.n(App(v4, v3));
    let witness = a.n(Transport(v4, v0, v1));
    let domains = [ty, family, v1, v2, p, hx];
    let good = a.close(&domains, goal, witness);
    assert_eq!(dependent::check(&a.0, &[good]), Ok(()));
    let bad = a.close(&domains, wrong_target, witness);
    assert_eq!(dependent::check(&a.0, &[bad]), Err(Error::Mismatch));
    let bad = a.close(&[ty, family, v1, v2, p, hy], goal, witness);
    assert_eq!(dependent::check(&a.0, &[bad]), Err(Error::Mismatch));
}
