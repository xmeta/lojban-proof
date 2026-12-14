use lojban_proof::{
    certificate::{encode, verify, Error, MAX_BYTES},
    dependent::{Definition, Expr::*},
};

fn def(ty: usize, value: usize) -> Definition {
    Definition { ty, value }
}

#[test]
fn canonical_renumbering_sharing_and_unused_nodes() {
    let a = [
        Sort(0),
        Var(0),
        Var(1),
        Pi(1, 2),
        Pi(0, 3),
        Lam(1, 1),
        Lam(0, 5),
    ];
    let b = [
        Var(1),
        Sort(9),
        Var(0),
        Sort(0),
        Pi(2, 0),
        Pi(3, 4),
        Var(0),
        Lam(2, 6),
        Lam(3, 7),
    ];
    let bytes = encode(&a, &[def(4, 6)]).unwrap();
    assert_eq!(bytes, encode(&b, &[def(5, 8)]).unwrap());
    let v = verify(&bytes).unwrap();
    assert_eq!(v.dependencies()[0].sort, 0);
    assert!(v.dependencies()[0].direct.is_empty());
    assert_eq!(encode(v.nodes(), v.definitions()).unwrap(), bytes);
    let lean = v.lean_candidate().unwrap();
    assert!(lean.contains("theorem lp0 :\n(∀ (x0 : (Sort 0)), (∀ (x1 : x0), x0))"));
    assert!(lean.contains("(fun (x0 : (Sort 0)) => (fun (x1 : x0) => x1))"));
}

#[test]
fn definition_theorem_and_transitive_dependencies() {
    let nodes = [
        Sort(0),
        Sort(1),
        Var(0),
        Var(1),
        Pi(2, 3),
        Pi(0, 4),
        Lam(2, 2),
        Lam(0, 6),
        Global(0),
        Global(1),
        Global(2),
    ];
    let ds = [def(5, 7), def(5, 8), def(5, 9), def(5, 10), def(1, 0)];
    let v = verify(&encode(&nodes, &ds).unwrap()).unwrap();
    assert_eq!(v.dependencies()[3].direct, [2]);
    assert_eq!(v.dependencies()[3].transitive, [0, 1, 2]);
    assert_eq!(v.dependencies()[4].sort, 2);
    assert_eq!(v.matching_theorems(0).unwrap(), [0, 1, 2, 3]);
    assert!(v.matching_theorems(4).unwrap().is_empty());
    assert_eq!(v.affected_by(0).unwrap(), [0, 1, 2, 3]);
    assert_eq!(v.affected_by(2).unwrap(), [2, 3]);
    assert_eq!(v.affected_by(4).unwrap(), [4]);
    assert_eq!(v.affected_by(5), Err(Error::Malformed));
    assert!(v.lean_candidate().unwrap().contains("def lp4"));
}

#[test]
fn dependencies_in_declared_type_are_not_omitted() {
    let nodes = [
        Sort(0),
        Sort(1),
        Var(0),
        Var(1),
        Pi(2, 3),
        Pi(0, 4),
        Lam(2, 2),
        Lam(0, 6),
        Global(0),
    ];
    let ds = [def(0, 5), def(8, 7)];
    let v = verify(&encode(&nodes, &ds).unwrap()).unwrap();
    assert_eq!(v.dependencies()[1].direct, [0]);
    let slice = verify(&v.dependency_certificate(1).unwrap()).unwrap();
    assert_eq!(slice.definitions().len(), 2);
    assert_eq!(slice.dependencies()[1].direct, [0]);
}

#[test]
fn dependency_slice_preserves_closed_environment_and_ignores_unrelated_definitions() {
    let nodes = [
        Sort(0),
        Sort(1),
        Var(0),
        Var(1),
        Pi(2, 3),
        Pi(0, 4),
        Lam(2, 2),
        Lam(0, 6),
        Global(0),
        Global(1),
        Global(2),
        Global(3),
    ];
    let base = verify(&encode(&nodes, &[def(5, 7), def(5, 8), def(5, 9)]).unwrap()).unwrap();
    // Insert an unrelated definition before the referenced chain and another
    // after it; the remapped selected closure must be byte-identical.
    let larger = verify(
        &encode(
            &nodes,
            &[def(1, 0), def(5, 7), def(5, 9), def(5, 10), def(1, 0)],
        )
        .unwrap(),
    )
    .unwrap();
    let expected = base.dependency_certificate(2).unwrap();
    assert_eq!(larger.dependency_certificate(3).unwrap(), expected);
    let rechecked = verify(&expected).unwrap();
    assert_eq!(rechecked.definitions().len(), 3);
    assert_eq!(rechecked.dependencies()[2].direct, [1]);
    assert_eq!(rechecked.dependencies()[2].transitive, [0, 1]);
    assert_eq!(rechecked.dependency_certificate(2).unwrap(), expected);
    assert_ne!(larger.dependency_certificate(4).unwrap(), expected);
    assert_eq!(larger.dependency_certificate(5), Err(Error::Malformed));
}

#[test]
fn malformed_mutated_and_noncanonical_inputs_fail() {
    let nodes = [
        Sort(0),
        Var(0),
        Var(1),
        Pi(1, 2),
        Pi(0, 3),
        Lam(1, 1),
        Lam(0, 5),
    ];
    let bytes = encode(&nodes, &[def(4, 6)]).unwrap();
    for n in 0..bytes.len() {
        assert!(verify(&bytes[..n]).is_err());
    }
    let mut bad = bytes.clone();
    bad[16] = 255;
    assert_eq!(verify(&bad).unwrap_err(), Error::Malformed);
    let mut bad = bytes.clone();
    let end = bad.len();
    bad[end - 4..].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(verify(&bad).is_err());
    let mut bad = bytes.clone();
    bad[8..12].copy_from_slice(&4097u32.to_le_bytes());
    assert_eq!(verify(&bad).unwrap_err(), Error::Limit);
    let mut extra = bytes.clone();
    let end = extra.len() - 8;
    extra.splice(end..end, [0; 9]); // valid unused Sort(0)
    let n = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) + 1;
    extra[8..12].copy_from_slice(&n.to_le_bytes());
    assert_eq!(verify(&extra).unwrap_err(), Error::NonCanonical);
    assert_eq!(verify(&vec![0; MAX_BYTES + 1]).unwrap_err(), Error::Limit);
    assert!(encode(&[Sort(0)], &[]).is_err());
    assert!(encode(&[Sort(0), Global(0)], &[def(0, 1)]).is_err());
    assert!(encode(&[Sort(0), Pi(1, 0)], &[]).is_err());
}

#[test]
fn independently_lowered_goal_matches_only_the_intended_theorem() {
    use lojban_proof::{shared_ir::lower_implication_goal, Type};
    // Same closed theorem as the first certificate test, with different
    // sharing/renumbering from the independently lowered source goal.
    let nodes = [
        Sort(0),
        Var(0),
        Var(1),
        Pi(1, 2),
        Pi(0, 3),
        Lam(1, 1),
        Lam(0, 5),
    ];
    let v = verify(&encode(&nodes, &[def(4, 6)]).unwrap()).unwrap();
    let same = lower_implication_goal(&[Type::Atom(0), Type::Arrow(0, 0)], 1, &[0]).unwrap();
    assert!(v.matches_implication_goal(&same).unwrap());
    let different = lower_implication_goal(
        &[Type::Atom(0), Type::Atom(1), Type::Arrow(0, 1)],
        2,
        &[0, 1],
    )
    .unwrap();
    assert!(!v.matches_implication_goal(&different).unwrap());
    let extra = verify(&encode(&nodes, &[def(4, 6), def(4, 6)]).unwrap()).unwrap();
    assert!(!extra.matches_implication_goal(&same).unwrap());
    let non_theorem = verify(&encode(&[Sort(1), Sort(0)], &[def(0, 1)]).unwrap()).unwrap();
    assert!(!non_theorem.matches_implication_goal(&same).unwrap());
}
