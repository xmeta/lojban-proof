use lojban_proof::{
    dependent::{Definition, Error},
    universe::{self, Expr::*, Level::*, SortClass::*},
};
fn def(ty: usize, value: usize) -> Definition {
    Definition { ty, value }
}

#[test]
fn symbolic_universe_algebra_and_zero_branches() {
    let levels = [
        Zero,
        Param(0),
        Param(1),
        Succ(0),
        Max(1, 2),
        Max(2, 1),
        IMax(1, 2),
        IMax(1, 0),
        Succ(2),
        IMax(1, 8),
        Max(1, 8),
        Max(1, 3),
        IMax(1, 1),
        Succ(4),
        Succ(1),
        Max(14, 8),
        IMax(1, 6),
        IMax(1, 2),
        Max(3, 1),
    ];
    for (a, b) in [
        (4, 5),
        (7, 0),
        (9, 10),
        (12, 1),
        (13, 15),
        (16, 17),
        (11, 18),
    ] {
        assert_eq!(universe::equivalent(2, &levels, a, b), Ok(true), "{a},{b}");
    }
    for (a, b) in [(6, 4), (1, 11), (1, 2), (4, 13)] {
        assert_eq!(universe::equivalent(2, &levels, a, b), Ok(false), "{a},{b}");
    }
}

#[test]
fn generated_level_dags_agree_with_independent_concrete_evaluator() {
    // Deterministic small DAGs. This is an independent finite differential
    // test, not the justification for universal equivalence.
    let mut seed = 0x39a51bcdu32;
    for _ in 0..8 {
        let mut levels = vec![Zero, Param(0), Param(1)];
        for i in 3..32 {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            let a = (seed as usize) % i;
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            let b = (seed as usize) % i;
            levels.push(match (seed >> 24) % 3 {
                0 => Succ(a),
                1 => Max(a, b),
                _ => IMax(a, b),
            });
        }
        let mut signatures = vec![Vec::new(); levels.len()];
        for x in 0..=33u32 {
            for y in 0..=33u32 {
                let mut v = Vec::new();
                for (i, level) in levels.iter().enumerate() {
                    let k = match *level {
                        Zero => 0,
                        Param(0) => x,
                        Param(1) => y,
                        Param(_) => unreachable!(),
                        Succ(a) => v[a] + 1,
                        Max(a, b) => std::cmp::max(v[a], v[b]),
                        IMax(a, b) => {
                            if v[b] == 0 {
                                0
                            } else {
                                std::cmp::max(v[a], v[b])
                            }
                        }
                    };
                    v.push(k);
                    signatures[i].push(k);
                }
            }
        }
        for a in 0..levels.len() {
            for b in 0..=a {
                assert_eq!(
                    universe::equivalent(2, &levels, a, b),
                    Ok(signatures[a] == signatures[b]),
                    "{levels:?}, {a},{b}"
                );
            }
        }
    }
}

#[test]
fn polymorphic_identity_and_reflexivity_are_checked_uniformly() {
    let levels = [Zero, Param(0)];
    // ∀ A : Sort u, A → A ; fun A x => x
    let nodes = [
        Sort(1),
        Var(0),
        Var(1),
        Pi(1, 2),
        Pi(0, 3),
        Lam(1, 1),
        Lam(0, 5),
        Eq(1, 1),
        Pi(1, 7),
        Pi(0, 8),
        Refl(1),
        Lam(1, 10),
        Lam(0, 11),
        Global(0),
        Global(1),
    ];
    assert_eq!(
        universe::check(
            1,
            &levels,
            &nodes,
            &[def(4, 6), def(9, 12), def(4, 13), def(9, 14)]
        ),
        Ok(vec![Varies, AlwaysProp, Varies, AlwaysProp])
    );
    assert_eq!(
        universe::check(1, &levels, &nodes, &[def(9, 6)]),
        Err(Error::Mismatch)
    );
    assert_eq!(
        universe::check(1, &levels, &nodes, &[def(4, 13)]),
        Err(Error::Unbound)
    );
}

#[test]
fn symbolic_sort_conversion_and_imax_are_not_specialization() {
    let levels = [
        Zero,
        Param(0),
        Param(1),
        Succ(1),
        Max(1, 2),
        Max(2, 1),
        Succ(5),
        IMax(3, 1),
        Max(3, 1),
        Succ(0),
        IMax(3, 0),
    ];
    let nodes = [
        Sort(4),
        Sort(6),
        Sort(1),
        Var(0),
        Pi(2, 3),
        Sort(7),
        Sort(8),
        Sort(10),
        Sort(0),
    ];
    assert_eq!(
        universe::check(2, &levels, &nodes, &[def(1, 0), def(5, 4)]),
        Ok(vec![AlwaysType, AlwaysType])
    );
    assert_eq!(
        universe::check(2, &levels, &nodes, &[def(6, 4)]),
        Err(Error::Mismatch)
    );
    // A: Sort u is not uniformly a proposition or Type 0.
    assert_eq!(
        universe::check(2, &levels, &nodes, &[def(7, 2)]),
        Err(Error::Mismatch)
    );
    // Identical zero normal forms must compare semantically even if IDs differ.
    let levels = [Zero, Param(0), IMax(1, 0), Succ(0)];
    let nodes = [Sort(2), Sort(3)];
    assert_eq!(
        universe::check(1, &levels, &nodes, &[def(1, 0)]),
        Ok(vec![AlwaysType])
    );
}

#[test]
fn symbolic_inputs_fail_closed_and_concrete_api_stays_separate() {
    assert_eq!(universe::equivalent(7, &[Zero], 0, 0), Err(Error::Limit));
    assert_eq!(
        universe::equivalent(6, &[Zero, Param(6)], 0, 0),
        Err(Error::Unbound)
    );
    assert_eq!(
        universe::equivalent(1, &[Zero, Succ(1)], 0, 0),
        Err(Error::Malformed)
    );
    assert_eq!(
        universe::equivalent(0, &vec![Zero; 4096], 0, 4095),
        Ok(true)
    );
    assert_eq!(
        universe::equivalent(0, &vec![Zero; 4097], 0, 0),
        Err(Error::Limit)
    );
    assert_eq!(
        universe::check(1, &[Zero], &[Sort(1)], &[]),
        Err(Error::Malformed)
    );
    assert_eq!(
        universe::check(1, &[Zero], &[Refl(0)], &[]),
        Err(Error::Malformed)
    );
    assert_eq!(
        universe::check(1, &[Zero], &[Transport(0, 0, 0)], &[]),
        Err(Error::Malformed)
    );
    // Concrete API remains independent and returns actual integer sorts.
    use lojban_proof::dependent::{self, Expr as E};
    assert_eq!(
        dependent::check_classified(&[E::Sort(0), E::Sort(1)], &[def(1, 0)]),
        Ok(vec![2])
    );
}

#[test]
fn symbolic_transport_between_arbitrary_universes() {
    // A : Sort u, m : A → Sort v, x y : A, p : x=y, h : m x.
    // Transport m h p : m y, even for u=0 or v=0.
    let levels = [Zero, Param(0), Param(1)];
    let mut nodes = vec![Sort(1), Sort(2), Var(0), Var(1), Var(2), Var(3), Var(4)];
    let mut add = |e| {
        let id = nodes.len();
        nodes.push(e);
        id
    };
    let family = add(Pi(2, 1));
    let p = add(Eq(3, 2));
    let hx = add(App(5, 4));
    let hy = add(App(5, 3));
    let goal = add(App(6, 4));
    let wrong_goal = add(App(6, 5));
    let witness = add(Transport(6, 2, 3));
    let mut close = |domains: &[usize], goal, witness| {
        let (mut t, mut v) = (goal, witness);
        for &a in domains.iter().rev() {
            t = add(Pi(a, t));
            v = add(Lam(a, v));
        }
        def(t, v)
    };
    let good = close(&[0, family, 3, 4, p, hx], goal, witness);
    let bad_direction = close(&[0, family, 3, 4, p, hy], goal, witness);
    let bad_target = close(&[0, family, 3, 4, p, hx], wrong_goal, witness);
    assert_eq!(
        universe::check(2, &levels, &nodes, &[good]),
        Ok(vec![Varies])
    );
    assert_eq!(
        universe::check(2, &levels, &nodes, &[bad_direction]),
        Err(Error::Mismatch)
    );
    assert_eq!(
        universe::check(2, &levels, &nodes, &[bad_target]),
        Err(Error::Mismatch)
    );
}

#[test]
fn levels_are_not_bounded_by_a_sampled_numeric_range() {
    let mut levels = vec![Zero, Param(0)];
    let mut constant = 0;
    for _ in 0..128 {
        levels.push(Succ(constant));
        constant = levels.len() - 1;
    }
    levels.push(Max(1, constant));
    assert_eq!(
        universe::equivalent(6, &levels, constant, levels.len() - 1),
        Ok(false)
    );
    levels.extend([Param(5), IMax(1, levels.len()), Max(1, levels.len())]);
    let n = levels.len();
    assert_eq!(universe::equivalent(6, &levels, n - 2, n - 1), Ok(false));
}
