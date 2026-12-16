use lojban_proof::structural::{Error, Family::*, Fold, Op::*};

#[test]
fn arithmetic_and_limits() {
    let add = Fold::check(
        Nat,
        &[Parameter],
        &[Field(0), Alias(0), Recur(1), Literal(1), Add(2, 3)],
    )
    .unwrap();
    let mul = Fold::check(
        Nat,
        &[Literal(0)],
        &[Field(0), Recur(0), Parameter, Add(1, 2)],
    )
    .unwrap();
    let fact = Fold::check(
        Nat,
        &[Literal(1)],
        &[Field(0), Recur(0), Scrutinee, Mul(1, 2)],
    )
    .unwrap();
    for n in 0..=20 {
        assert_eq!(add.nat(n, 7), Ok(n as u64 + 7));
        assert_eq!(mul.nat(n, 7), Ok(n as u64 * 7));
        assert_eq!(fact.nat(n, 0), Ok((1..=n as u64).product()));
    }
    assert_eq!(fact.nat(21, 0), Err(Error::Limit));
    assert_eq!(add.nat(1, u64::MAX), Err(Error::Limit));
    assert_eq!(add.nat(4095, 0), Ok(4095));
    assert_eq!(add.nat(4096, 0), Err(Error::Limit));
    assert_eq!(add.nat(usize::MAX, 0), Err(Error::Limit));
    assert_eq!(add.list(&[], 0), Err(Error::Malformed));
}

#[test]
fn list_right_fold() {
    let length = Fold::check(
        List,
        &[Literal(0)],
        &[Field(1), Recur(0), Literal(1), Add(1, 2)],
    )
    .unwrap();
    let digits = Fold::check(
        List,
        &[Parameter],
        &[
            Field(1),
            Alias(0),
            Recur(1),
            Literal(10),
            Mul(2, 3),
            Field(0),
            Add(4, 5),
        ],
    )
    .unwrap();
    assert_eq!(length.list(&[7, 8, 9], 0), Ok(3));
    assert_eq!(length.list(&[], 0), Ok(0));
    assert_eq!(digits.list(&[1, 2, 3], 4), Ok(4321));
    assert_eq!(digits.list(&[], 4), Ok(4));
}

#[test]
fn reject_disguised_calls_even_in_dead_code() {
    for step in [
        vec![Scrutinee, Alias(0), Recur(1)],
        vec![Field(0), Literal(1), Add(0, 1), Alias(2), Recur(3)],
        vec![Parameter, Recur(0), Literal(0)],
        vec![Field(0), Recur(0), Recur(1)],
    ] {
        assert_eq!(
            Fold::check(Nat, &[Literal(0)], &step).unwrap_err(),
            Error::NonStructural
        );
    }
    for arg in [Field(0), Scrutinee, Parameter] {
        assert_eq!(
            Fold::check(List, &[Literal(0)], &[arg, Alias(0), Recur(1)]).unwrap_err(),
            Error::NonStructural
        );
    }
    for step in [
        vec![],
        vec![Alias(0)],
        vec![Field(1)],
        vec![Scrutinee],
        vec![Field(1), Add(0, 0)],
        vec![Recur(usize::MAX)],
    ] {
        assert_eq!(
            Fold::check(List, &[Literal(0)], &step).unwrap_err(),
            Error::Malformed
        );
    }
    assert_eq!(
        Fold::check(Nat, &[Field(0)], &[Literal(0)]).unwrap_err(),
        Error::Malformed
    );
}
#[test]
fn budget_is_inclusive() {
    let f = Fold::check(Nat, &[Literal(0); 25], &[Literal(1); 25]).unwrap();
    assert_eq!(f.nat(3999, 0), Ok(1));
    assert_eq!(f.nat(4000, 0), Err(Error::Limit));
    assert_eq!(
        Fold::check(Nat, &[Literal(0); 4097], &[]).unwrap_err(),
        Error::Limit
    );
}

#[test]
fn list_map_preserves_order_multiplicity_and_limits() {
    use lojban_proof::structural::ListMap;
    let m = ListMap::check(&[
        Field(0),
        Alias(0),
        Parameter,
        Mul(1, 2),
        Literal(1),
        Add(3, 4),
    ])
    .unwrap();
    assert_eq!(m.apply(&[], 2), Ok(vec![]));
    assert_eq!(m.apply(&[3, 1, 3, 2], 2), Ok(vec![7, 3, 7, 5]));
    assert_eq!(m.apply(&[u64::MAX, 0], 1), Err(Error::Limit));
    assert_eq!(m.apply(&[1; 4096], 1), Err(Error::Limit));
    for op in [Scrutinee, Field(1), Recur(0), Alias(1)] {
        assert!(ListMap::check(&[Field(0), op, Literal(1)]).is_err());
    }
}
