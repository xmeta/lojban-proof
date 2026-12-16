use lojban_proof::{
    countermodel::{find, verify, Error, Search},
    shared_ir::lower_implication_goal,
    Type::*,
};

#[test]
fn verified_model_and_mutations() {
    let types = [Atom(7), Atom(20), Arrow(0, 1), Arrow(0, 0)];
    let goal = lower_implication_goal(&types, 2, &[7, 20]).unwrap();
    let Search::RefutedWithModel(model) = find(&types, 2, &[7, 20], 4).unwrap() else {
        panic!("missing countermodel");
    };
    assert_eq!(model, [(7, true), (20, false)]);
    assert_eq!(verify(&goal, &model), Ok(true));
    let other = lower_implication_goal(&types, 3, &[7, 20]).unwrap();
    assert_eq!(verify(&other, &model), Ok(false));
    assert_eq!(verify(&goal, &[(7, true), (20, true)]), Ok(false));
    assert_eq!(verify(&goal, &[(7, true)]), Err(Error::InvalidModel));
    assert_eq!(
        verify(&goal, &[(20, false), (7, true)]),
        Err(Error::InvalidModel)
    );
    assert_eq!(
        verify(&goal, &[(7, true), (7, false)]),
        Err(Error::InvalidModel)
    );
}

#[test]
fn peirce_and_limits_are_not_proofs() {
    let types = [Atom(0), Atom(1), Arrow(0, 1), Arrow(2, 0), Arrow(3, 0)];
    assert_eq!(
        find(&types, 4, &[0, 1], 4),
        Ok(Search::NoCountermodelWithinBound)
    );
    assert_eq!(find(&types, 4, &[0, 1], 3), Ok(Search::Limit));
    assert_eq!(find(&types, 2, &[0, 1], 0), Ok(Search::Limit));
    assert_eq!(find(&types, 2, &[0, 1], 1), Ok(Search::Limit));
    assert!(find(&types, 2, &[1], 4).is_err());
    assert!(find(&[Arrow(0, 0)], 0, &[], 1).is_err());
    assert!(find(&types, 99, &[0, 1], 4).is_err());
    let many: Vec<_> = (0..17).collect();
    assert_eq!(find(&[Atom(0)], 0, &many, usize::MAX), Ok(Search::Limit));
}

#[test]
fn compare_all_small_formulas_against_truth_table() {
    // Each table is a four-bit truth vector. Build two levels of arrows,
    // including repeated nodes and asymmetric binder positions.
    let mut types = vec![Atom(0), Atom(1)];
    let mut tables = vec![0b1010u8, 0b1100u8];
    for bound in [2, 6] {
        for a in 0..bound {
            for b in 0..bound {
                types.push(Arrow(a, b));
                tables.push((!tables[a] | tables[b]) & 0b1111);
            }
        }
    }
    for (id, &table) in tables.iter().enumerate() {
        let goal = lower_implication_goal(&types, id, &[0, 1]).unwrap();
        for bits in 0..4 {
            let model = [(0, bits & 1 != 0), (1, bits & 2 != 0)];
            assert_eq!(verify(&goal, &model), Ok(table & (1 << bits) == 0));
        }
        match find(&types, id, &[0, 1], 4).unwrap() {
            Search::RefutedWithModel(model) => {
                assert_ne!(table, 15);
                assert_eq!(verify(&goal, &model), Ok(true));
            }
            Search::NoCountermodelWithinBound => assert_eq!(table, 15),
            Search::Limit => panic!("unexpected limit in tiny corpus"),
        }
    }
}

#[test]
fn portable_artifact_binds_assumptions_goal_and_assignment() {
    use lojban_proof::countermodel::{
        encode_artifact, find_under, verify_artifact, verify_under, MAX_ARTIFACT_BYTES,
    };
    let types = [Atom(7), Atom(20), Arrow(0, 1), Arrow(0, 0)];
    let atoms = [7, 20];
    let lower = |id| lower_implication_goal(&types, id, &atoms).unwrap();
    let goal = lower(1);
    let assumptions = [lower(0)];
    let Search::RefutedWithModel(model) = find_under(&types, 1, &[0], &atoms, 4).unwrap() else {
        panic!("missing model");
    };
    assert_eq!(model, [(7, true), (20, false)]);
    assert_eq!(verify_under(&goal, &assumptions, &model), Ok(true));
    let bytes = encode_artifact(&goal, &assumptions, &model).unwrap();
    assert_eq!(encode_artifact(&goal, &assumptions, &model).unwrap(), bytes);
    assert_eq!(
        verify_artifact(&goal, &assumptions, &bytes),
        Ok(model.clone())
    );
    // Both goals are false under this assignment; changing the proposition
    // still fails. Missing or substituted assumptions also fail.
    assert_eq!(verify_under(&lower(2), &assumptions, &model), Ok(true));
    assert_eq!(
        verify_artifact(&lower(2), &assumptions, &bytes),
        Err(Error::InvalidModel)
    );
    assert_eq!(
        verify_artifact(&goal, &[], &bytes),
        Err(Error::InvalidModel)
    );
    assert_eq!(
        verify_artifact(&goal, &[lower(3)], &bytes),
        Err(Error::InvalidModel)
    );
    assert_eq!(
        encode_artifact(&goal, &assumptions, &[(7, false), (20, false)]),
        Err(Error::InvalidModel)
    );
    assert_eq!(
        encode_artifact(&goal, &assumptions, &[(7, true), (20, true)]),
        Err(Error::InvalidModel)
    );
    for n in 0..bytes.len() {
        assert!(verify_artifact(&goal, &assumptions, &bytes[..n]).is_err());
    }
    let mut bad = bytes.clone();
    bad.push(0);
    assert!(verify_artifact(&goal, &assumptions, &bad).is_err());
    for i in 0..bytes.len() {
        let mut bad = bytes.clone();
        bad[i] ^= 0xff;
        assert!(
            verify_artifact(&goal, &assumptions, &bad).is_err(),
            "byte {i}"
        );
    }
    assert_eq!(
        verify_artifact(&goal, &assumptions, &vec![0; MAX_ARTIFACT_BYTES + 1]),
        Err(Error::Limit)
    );
    assert_eq!(
        find_under(&types, 1, &[1], &atoms, 4),
        Ok(Search::NoCountermodelWithinBound)
    );
    assert_eq!(find_under(&types, 1, &[0], &atoms, 1), Ok(Search::Limit));
    assert_eq!(
        find_under(&types, 1, &[0; 17], &atoms, 4),
        Ok(Search::Limit)
    );
    assert!(find_under(&types, 1, &[99], &atoms, 4).is_err());
    let mismatched = lower_implication_goal(&[Atom(20)], 0, &[20]).unwrap();
    assert_eq!(
        verify_artifact(&goal, &[mismatched], &bytes),
        Err(Error::InvalidModel)
    );
}
