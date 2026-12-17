use lojban_proof::{
    certificate::{encode, encode_v2, verify, verify_v2, Error, MAX_BYTES, MAX_BYTES_V2},
    dependent::{Definition, Expr, Expr::*},
};
fn def(ty: usize, value: usize) -> Definition {
    Definition { ty, value }
}

// A closed environment. The three transport children separately reference
// the motive (global 1), the base (global 2), and the proof (global 3).
// Global 0 is unrelated; the dependency slice must remove it.
const NODES: [Expr; 13] = [
    Sort(0),
    Sort(1),
    Var(0),
    Pi(0, 2),
    Lam(0, 0),
    Pi(0, 1),
    Eq(3, 3),
    Refl(3),
    Global(1),
    Global(2),
    Global(3),
    Transport(8, 9, 10),
    Sort(2),
];
const DEFS: [Definition; 5] = [
    Definition { ty: 1, value: 0 },
    Definition { ty: 5, value: 4 },
    Definition { ty: 0, value: 3 },
    Definition { ty: 6, value: 7 },
    Definition { ty: 0, value: 11 },
];

#[test]
fn transport_certificate_tracks_all_children_and_remaps_globals() {
    let bytes = encode_v2(&NODES, &DEFS).unwrap();
    assert_eq!(&bytes[..8], b"LPCORE02");
    let v = verify_v2(&bytes).unwrap();
    assert_eq!(v.dependencies()[4].direct, [1, 2, 3]);
    assert_eq!(v.dependencies()[4].transitive, [1, 2, 3]);
    assert_eq!(v.dependencies()[4].sort, 1);
    assert_eq!(encode_v2(v.nodes(), v.definitions()).unwrap(), bytes);
    let slice = v.dependency_certificate(4).unwrap();
    let s = verify_v2(&slice).unwrap();
    assert_eq!(s.definitions().len(), 4);
    assert_eq!(s.dependencies()[3].direct, [0, 1, 2]);
    assert_eq!(s.dependencies()[3].transitive, [0, 1, 2]);
    assert_eq!(s.dependency_certificate(3).unwrap(), slice);
    let lean = s.lean_candidate().unwrap();
    assert!(lean.contains("set_option debug.skipKernelTC false"));
    assert!(lean.contains("def lp2 :"));
    assert!(lean.contains("(Eq.rec (motive := fun lpz _ => (lp0 lpz)) lp1 lp2)"));
    assert!(!lean.contains("sorry"));
    assert!(!lean.contains(":= by"));
    assert!(verify(&slice).is_err());
    assert!(encode(&NODES, &DEFS).is_err());
}

#[test]
fn versioned_records_and_mutations_fail_closed() {
    let bytes = encode_v2(&NODES, &DEFS).unwrap();
    let v = verify_v2(&bytes).unwrap();
    let n = v.nodes().len();
    assert_eq!(bytes.len(), 16 + n * 13 + DEFS.len() * 8);
    for i in 0..bytes.len() {
        assert!(verify_v2(&bytes[..i]).is_err(), "prefix {i}");
    }
    let mut bad = bytes.clone();
    bad.push(0);
    assert!(verify_v2(&bad).is_err());
    let mut bad = bytes.clone();
    bad[..8].copy_from_slice(b"LPCORE01");
    assert!(verify(&bad).is_err());
    let mut bad = bytes.clone();
    bad[8..12].copy_from_slice(&4097u32.to_le_bytes());
    assert_eq!(verify_v2(&bad).unwrap_err(), Error::Limit);
    let mut bad = bytes.clone();
    bad[12..16].copy_from_slice(&0u32.to_le_bytes());
    assert_eq!(verify_v2(&bad).unwrap_err(), Error::Malformed);
    for (id, node) in v.nodes().iter().enumerate() {
        let pos = 16 + id * 13;
        let mut bad = bytes.clone();
        bad[pos] = 255;
        assert_eq!(verify_v2(&bad).unwrap_err(), Error::Malformed);
        // Every unused field is required to be zero.
        let arity = match node {
            Sort(_) | Var(_) | Global(_) | Refl(_) => 1,
            Pi(..) | Lam(..) | App(..) | Eq(..) => 2,
            Transport(..) => 3,
        };
        for field in arity..3 {
            let mut bad = bytes.clone();
            bad[pos + 1 + 4 * field..pos + 5 + 4 * field].copy_from_slice(&1u32.to_le_bytes());
            assert_eq!(verify_v2(&bad).unwrap_err(), Error::Malformed);
        }
        let children = if matches!(node, Sort(_) | Var(_) | Global(_)) {
            0
        } else {
            arity
        };
        for field in 0..children {
            let mut bad = bytes.clone();
            bad[pos + 1 + 4 * field..pos + 5 + 4 * field]
                .copy_from_slice(&(id as u32).to_le_bytes());
            assert!(matches!(verify_v2(&bad), Err(Error::Kernel(_))));
        }
    }
    // A well-formed but unused record is not canonical.
    let mut bad = bytes.clone();
    bad.splice(16 + 13 * n..16 + 13 * n, [0u8; 13]);
    bad[8..12].copy_from_slice(&((n + 1) as u32).to_le_bytes());
    assert_eq!(verify_v2(&bad).unwrap_err(), Error::NonCanonical);
    let mut bad = bytes.clone();
    // Replace the final value with its declared type (Prop : Type).
    let end = bad.len();
    let ty = bad[end - 8..end - 4].to_vec();
    bad[end - 4..].copy_from_slice(&ty);
    assert!(verify_v2(&bad).is_err());
    assert_eq!(
        verify_v2(&vec![0; MAX_BYTES_V2 + 1]).unwrap_err(),
        Error::Limit
    );
    assert_eq!(verify(&vec![0; MAX_BYTES + 1]).unwrap_err(), Error::Limit);
}

#[test]
fn v1_wire_compatibility_and_v2_explicit_opt_in() {
    let nodes = [
        Sort(0),
        Var(0),
        Var(1),
        Pi(1, 2),
        Pi(0, 3),
        Lam(1, 1),
        Lam(0, 5),
    ];
    let ds = [def(4, 6)];
    let old = encode(&nodes, &ds).unwrap();
    // Exact fixture derived from the pre-v2 postorder encoding.
    let mut expected = b"LPCORE01".to_vec();
    expected.extend(7u32.to_le_bytes());
    expected.extend(1u32.to_le_bytes());
    for (tag, a, b) in [
        (0, 0u32, 0u32),
        (1, 0, 0),
        (1, 1, 0),
        (3, 1, 2),
        (3, 0, 3),
        (4, 1, 1),
        (4, 0, 5),
    ] {
        expected.push(tag);
        expected.extend(a.to_le_bytes());
        expected.extend(b.to_le_bytes());
    }
    expected.extend(4u32.to_le_bytes());
    expected.extend(6u32.to_le_bytes());
    assert_eq!(old, expected);
    let new = encode_v2(&nodes, &ds).unwrap();
    assert!(verify(&new).is_err());
    assert!(verify_v2(&old).is_err());
    let v = verify_v2(&new).unwrap();
    assert_eq!(v.nodes(), verify(&old).unwrap().nodes());
    assert_eq!(v.dependency_certificate(0).unwrap(), new);
}

#[test]
fn equality_goal_identity_does_not_reduce_or_ignore_endpoints() {
    // ∀ A : Type, ∀ x y : A, x=x versus y=y; both provable.
    let nodes = [
        Sort(1),
        Var(0),
        Var(1),
        Var(2),
        Eq(2, 2),
        Eq(1, 1),
        Pi(2, 4),
        Pi(1, 6),
        Pi(0, 7),
        Refl(2),
        Lam(2, 9),
        Lam(1, 10),
        Lam(0, 11),
        Pi(2, 5),
        Pi(1, 13),
        Pi(0, 14),
    ];
    let bytes = encode_v2(&nodes, &[def(8, 12)]).unwrap();
    let v = verify_v2(&bytes).unwrap();
    assert!(v.matches_closed_goal(&nodes, 8).unwrap());
    assert!(!v.matches_closed_goal(&nodes, 15).unwrap());
}
