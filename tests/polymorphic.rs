use lojban_proof::{
    dependent::{Definition, Error},
    polymorphic::{
        self, Declaration, Expr::*, MAX_DECLARATIONS, MAX_INSTANCES, MAX_INSTANCE_DEPTH,
    },
    universe::{Level::*, SortClass::*},
};

fn decl(
    params: usize,
    levels: Vec<lojban_proof::universe::Level>,
    nodes: Vec<polymorphic::Expr>,
    ty: usize,
    value: usize,
) -> Declaration {
    Declaration {
        params,
        levels,
        nodes,
        definition: Definition { ty, value },
    }
}
fn identity() -> Declaration {
    decl(
        1,
        vec![Param(0)],
        vec![
            Sort(0),
            Var(0),
            Var(1),
            Pi(1, 2),
            Pi(0, 3),
            Lam(1, 1),
            Lam(0, 5),
        ],
        4,
        6,
    )
}
fn alias(
    params: usize,
    levels: Vec<lojban_proof::universe::Level>,
    ty_level: usize,
    target: usize,
    args: Vec<usize>,
) -> Declaration {
    decl(
        params,
        levels,
        vec![
            Sort(ty_level),
            Var(0),
            Var(1),
            Pi(1, 2),
            Pi(0, 3),
            Global(target, args),
        ],
        4,
        5,
    )
}

#[test]
fn independent_parameter_scopes_and_level_substitution() {
    let mut p = vec![identity()];
    p.push(alias(0, vec![Zero], 0, 0, vec![0]));
    p.push(alias(1, vec![Param(0), Succ(0)], 1, 0, vec![1]));
    p.push(alias(2, vec![Param(0), Param(1), Max(0, 1)], 2, 0, vec![2]));
    p.push(alias(
        2,
        vec![Param(0), Param(1), IMax(0, 1)],
        2,
        0,
        vec![2],
    ));
    // The alias at ordinal 4 uses imax of its two own arguments.
    // Swap them in the caller, then instantiate under fresh variables.
    p.push(alias(
        2,
        vec![Param(0), Param(1), IMax(1, 0)],
        2,
        4,
        vec![1, 0],
    ));
    p.push(alias(0, vec![Zero, Succ(0), IMax(1, 0)], 2, 4, vec![1, 0]));
    assert_eq!(
        polymorphic::check(&p),
        Ok(vec![
            Varies, AlwaysProp, AlwaysType, Varies, Varies, Varies, AlwaysProp
        ])
    );
    let mut bad = p.clone();
    bad[5].levels[2] = IMax(0, 1);
    assert_eq!(polymorphic::check(&bad), Err(Error::Mismatch));
    let mut bad = p.clone();
    bad[2].nodes[0] = Sort(0);
    assert_eq!(polymorphic::check(&bad), Err(Error::Mismatch));
}

#[test]
fn two_distinct_instances_and_delta_reduction_in_one_declaration() {
    // A : Sort u, B : Sort v, x : A, y : B
    // (id.{u} A x = x) → (id.{v} B y = y)
    // The proof returns refl y, using delta and beta conversion.
    let mut nodes = vec![Sort(0), Sort(1), Var(0), Var(1), Var(2), Var(3), Var(4)];
    let mut n = |e| {
        let i = nodes.len();
        nodes.push(e);
        i
    };
    let gu = n(Global(0, vec![0]));
    let gv = n(Global(0, vec![1]));
    let ux = n(App(gu, 5)); // A at index 3
    let ux = n(App(ux, 3)); // x at index 1
    let prem = n(Eq(ux, 3));
    // After the equality premise is bound: B index 3, y index 1.
    let vy = n(App(gv, 5));
    let vy = n(App(vy, 3));
    let goal = n(Eq(vy, 3));
    let proof = n(Refl(3));
    let mut t = goal;
    let mut v = proof;
    for a in [0, 1, 3, 3, prem].into_iter().rev() {
        t = n(Pi(a, t));
        v = n(Lam(a, v));
    }
    let p = vec![identity(), decl(2, vec![Param(0), Param(1)], nodes, t, v)];
    assert_eq!(polymorphic::check(&p), Ok(vec![Varies, AlwaysProp]));
    let mut bad = p.clone();
    // Conflate the second global's universe with the first.
    bad[1].nodes[gv] = Global(0, vec![0]);
    assert_eq!(polymorphic::check(&bad), Err(Error::Mismatch));
}

#[test]
fn universal_validation_cannot_be_replaced_by_one_specialization() {
    // Invalid for general u but valid if u=0. A concrete caller cannot
    // hide the malformed original declaration.
    let invalid = alias(1, vec![Param(0), Zero], 1, 0, vec![0]);
    let caller = alias(0, vec![Zero], 0, 1, vec![0]);
    assert_eq!(
        polymorphic::check(&[identity(), invalid, caller]),
        Err(Error::Mismatch)
    );
}

#[test]
fn rejects_invalid_unused_nodes_and_level_arguments() {
    let id = identity();
    let caller = alias(1, vec![Param(0)], 0, 0, vec![0]);
    for (node, err) in [
        (Global(0, vec![]), Error::Malformed),
        (Global(0, vec![0, 0]), Error::Malformed),
        (Global(0, vec![1]), Error::Malformed),
        (Global(1, vec![0]), Error::Unbound),
        (Global(2, vec![0]), Error::Unbound),
        (Sort(1), Error::Malformed),
        (App(6, 0), Error::Malformed),
        (Transport(0, 0, 6), Error::Malformed),
    ] {
        let mut d = caller.clone();
        d.nodes.push(node);
        assert_eq!(polymorphic::check(&[id.clone(), d]), Err(err));
    }
    let mut d = caller.clone();
    d.levels.push(Param(1));
    assert_eq!(polymorphic::check(&[id.clone(), d]), Err(Error::Unbound));
    let mut d = caller.clone();
    d.levels.push(Succ(1));
    assert_eq!(polymorphic::check(&[id.clone(), d]), Err(Error::Malformed));
    let mut d = caller;
    d.definition.value = d.nodes.len();
    assert_eq!(polymorphic::check(&[id, d]), Err(Error::Malformed));
}

#[test]
fn bounded_instances_and_shared_references() {
    // Each instantiation has two nodes and a unique level argument.
    let base = decl(1, vec![Param(0), Succ(0)], vec![Sort(1), Sort(0)], 0, 1);
    let root = |count: usize, repeat: bool| {
        let mut levels = vec![Zero, Succ(0)];
        let mut nodes = vec![Sort(1), Sort(0)];
        for i in 0..count {
            if i >= 2 && !repeat {
                levels.push(Succ(i - 1));
            }
            nodes.push(Global(0, vec![if repeat { 0 } else { i }]));
        }
        decl(0, levels, nodes, 0, 1)
    };
    assert_eq!(
        polymorphic::check(&[base.clone(), root(MAX_INSTANCES - 1, false)]),
        Ok(vec![AlwaysType, AlwaysType])
    );
    assert_eq!(
        polymorphic::check(&[base.clone(), root(MAX_INSTANCES, false)]),
        Err(Error::Limit)
    );
    assert_eq!(
        polymorphic::check(&[base, root(1024, true)]),
        Ok(vec![AlwaysType, AlwaysType])
    );
}

#[test]
fn declaration_and_dependency_depth_limits() {
    let base = decl(0, vec![Zero, Succ(0)], vec![Sort(1), Sort(0)], 0, 1);
    let mut p = vec![base.clone()];
    for i in 1..MAX_INSTANCE_DEPTH {
        p.push(decl(
            0,
            vec![Zero, Succ(0)],
            vec![Sort(1), Global(i - 1, vec![])],
            0,
            1,
        ));
    }
    assert!(polymorphic::check(&p).is_ok());
    p.push(decl(
        0,
        vec![Zero, Succ(0)],
        vec![Sort(1), Global(p.len() - 1, vec![])],
        0,
        1,
    ));
    assert_eq!(polymorphic::check(&p), Err(Error::Limit));
    assert_eq!(
        polymorphic::check(&vec![base; MAX_DECLARATIONS + 1]),
        Err(Error::Limit)
    );
}

#[test]
fn dependent_eval_apply_shape_with_explicit_universes() {
    // Manually constructed native analogue of the dependent evaluation
    // signature, not an imported Mathlib proof or a surface translation.
    let levels = vec![Param(0), Param(1)];
    let mut nodes = vec![Sort(0), Sort(1), Var(0), Var(1), Var(2), Var(3)];
    let mut n = |e| {
        let i = nodes.len();
        nodes.push(e);
        i
    };
    let family = n(Pi(2, 1)); // beta : A -> Sort v
    let family_at_y = n(App(4, 2));
    let f_type = n(Pi(4, family_at_y));
    let result_type = n(App(4, 3)); // beta x under A,beta,x,f
    let fx = n(App(2, 3));
    let mut ty = result_type;
    let mut value = fx;
    for a in [0, family, 3, f_type].into_iter().rev() {
        ty = n(Pi(a, ty));
        value = n(Lam(a, value));
    }
    let eval = decl(2, levels.clone(), nodes.clone(), ty, value);
    let mut n = |e| {
        let i = nodes.len();
        nodes.push(e);
        i
    };
    let g = n(Global(0, vec![0, 1]));
    let applied = n(App(g, 5));
    let applied = n(App(applied, 4));
    let applied = n(App(applied, 3));
    let applied = n(App(applied, 2));
    let mut ty = n(Eq(applied, fx));
    let mut value = n(Refl(fx));
    for a in [0, family, 3, f_type].into_iter().rev() {
        ty = n(Pi(a, ty));
        value = n(Lam(a, value));
    }
    let theorem = decl(2, levels, nodes, ty, value);
    let p = vec![eval, theorem];
    assert_eq!(polymorphic::check(&p), Ok(vec![Varies, AlwaysProp]));
    let mut bad = p.clone();
    bad[1].nodes[g] = Global(0, vec![1, 0]);
    assert_eq!(polymorphic::check(&bad), Err(Error::Mismatch));
}
