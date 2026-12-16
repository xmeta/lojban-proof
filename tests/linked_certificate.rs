use lojban_proof::{
    certificate::{
        export_linked_theorem, verify, verify_linked_theorem, LinkedCertificateError as E,
    },
    dependent::{Declaration, Definition, Expr::*},
    library::{link, lock_entry, Item, Linked, Module, Symbol},
};

fn item(name: &str, public: bool, declaration: Declaration) -> Item {
    Item {
        name: name.into(),
        public,
        declaration,
    }
}

fn def(ty: usize, value: usize) -> Declaration {
    Declaration::Definition(Definition { ty, value })
}

fn base() -> Module {
    Module {
        name: "base".into(),
        version: 1,
        imports: vec![],
        symbols: vec![Symbol::Local(0), Symbol::Local(2), Symbol::Local(4)],
        // forall P:Prop, P -> P; unrelated postulate at ordinal 0.
        nodes: vec![
            Sort(0),
            Var(0),
            Var(1),
            Pi(1, 2),
            Pi(0, 3),
            Lam(1, 1),
            Lam(0, 5),
            Global(0),
            Global(1),
            Global(2),
            Pi(7, 7),
            Lam(7, 1),
            Sort(1),
        ],
        items: vec![
            item("P", true, Declaration::Postulate { ty: 0 }),
            item("id", true, def(4, 6)),
            item("copy", true, def(4, 6)),
            item("alias", true, def(4, 8)),
            item("assumed_id", true, def(10, 11)),
            item("assumed_alias", true, def(10, 9)),
            item("axiom", true, Declaration::Postulate { ty: 4 }),
            item("not_theorem", true, def(12, 0)),
            item("private_id", false, def(4, 6)),
        ],
    }
}

fn importer() -> Module {
    Module {
        name: "user".into(),
        version: 1,
        imports: vec!["base".into()],
        symbols: vec![Symbol::Imported {
            module: "base".into(),
            name: "alias".into(),
        }],
        nodes: vec![Sort(0), Var(0), Var(1), Pi(1, 2), Pi(0, 3), Global(0)],
        items: vec![item("theorem", true, def(4, 5))],
    }
}

fn snapshot(modules: &[Module]) -> Linked {
    let mut lock: Vec<_> = modules.iter().map(|m| lock_entry(m).unwrap()).collect();
    lock.sort_by(|a, b| a.name.cmp(&b.name));
    link(modules, &lock).unwrap()
}

#[test]
fn export_rechecks_cross_module_transitive_closure_and_excludes_unrelated_postulate() {
    let modules = [base(), importer()];
    let linked = snapshot(&modules);
    let bytes = export_linked_theorem(&linked, "user", "theorem").unwrap();
    let v = verify(&bytes).unwrap();
    assert_eq!(v.definitions().len(), 3);
    assert_eq!(v.dependencies()[0].sort, 0);
    assert_eq!(v.dependencies()[1].direct, [0]);
    assert_eq!(v.dependencies()[2].direct, [1]);
    assert_eq!(v.dependencies()[2].transitive, [0, 1]);
    assert_eq!(v.dependency_certificate(2).unwrap(), bytes);
    assert!(verify_linked_theorem(&linked, "user", "theorem", &bytes).is_ok());
    let reversed = snapshot(&[importer(), base()]);
    assert_eq!(
        export_linked_theorem(&reversed, "user", "theorem").unwrap(),
        bytes
    );
    let mut unrelated = base();
    unrelated.version = 2;
    let changed = snapshot(&[unrelated, importer()]);
    assert_eq!(
        export_linked_theorem(&changed, "user", "theorem").unwrap(),
        bytes
    );
}

#[test]
fn refuses_missing_private_non_theorem_and_transitive_assumptions() {
    let linked = snapshot(&[base()]);
    for (name, error) in [
        ("missing", E::UnknownName),
        ("private_id", E::Private),
        ("P", E::NotTheorem),
        ("axiom", E::NotTheorem),
        ("not_theorem", E::NotTheorem),
        ("assumed_id", E::Assumptions),
        ("assumed_alias", E::Assumptions),
    ] {
        assert_eq!(export_linked_theorem(&linked, "base", name), Err(error));
    }
    let mut m = base();
    m.items[2].public = false; // alias uses copy, now private
    let linked = snapshot(&[m, importer()]);
    assert_eq!(
        export_linked_theorem(&linked, "user", "theorem"),
        Err(E::PrivateDependency)
    );
}

#[test]
fn verification_rejects_wrong_valid_closure_and_corruption() {
    let linked = snapshot(&[base(), importer()]);
    let bytes = export_linked_theorem(&linked, "user", "theorem").unwrap();
    let other = export_linked_theorem(&linked, "base", "id").unwrap();
    assert!(verify(&other).is_ok());
    assert_eq!(
        verify_linked_theorem(&linked, "user", "theorem", &other).unwrap_err(),
        E::Mismatch
    );
    assert_eq!(
        verify_linked_theorem(&linked, "base", "id", &bytes).unwrap_err(),
        E::Mismatch
    );
    let mut corrupted = bytes.clone();
    corrupted.push(0);
    assert!(matches!(
        verify_linked_theorem(&linked, "user", "theorem", &corrupted),
        Err(E::Certificate(_))
    ));
    // Same canonical closure does not authenticate a qualified name.
    assert!(verify_linked_theorem(&linked, "base", "copy", &other).is_ok());
}

#[test]
fn type_only_dependency_is_retained_and_rejected_if_private() {
    let mut m = Module {
        name: "types".into(),
        version: 1,
        imports: vec![],
        symbols: vec![Symbol::Local(0)],
        nodes: vec![
            Sort(0),
            Var(0),
            Var(1),
            Pi(1, 2),
            Pi(0, 3),
            Lam(1, 1),
            Lam(0, 5),
            Global(0),
        ],
        items: vec![
            item("statement", true, def(0, 4)),
            item("proof", true, def(7, 6)),
        ],
    };
    let linked = snapshot(&[m.clone()]);
    let bytes = export_linked_theorem(&linked, "types", "proof").unwrap();
    let v = verify(&bytes).unwrap();
    assert_eq!(v.definitions().len(), 2);
    assert_eq!(v.dependencies()[0].sort, 1);
    assert_eq!(v.dependencies()[1].sort, 0);
    assert_eq!(v.dependencies()[1].direct, [0]);
    m.items[0].public = false;
    assert_eq!(
        export_linked_theorem(&snapshot(&[m]), "types", "proof"),
        Err(E::PrivateDependency)
    );
}

#[test]
fn bound_identity_distinguishes_equal_closures_and_snapshot_changes() {
    use lojban_proof::certificate::{
        export_bound_linked_theorem as export, verify_bound_linked_theorem as check,
        BoundLinkedCertificateError as B,
    };
    let linked = snapshot(&[base(), importer()]);
    let proof = export(&linked, "base", "id").unwrap();
    assert!(check(&linked, "base", "id", &proof).is_ok());
    assert_eq!(
        check(&linked, "base", "copy", &proof).unwrap_err(),
        B::IdentityMismatch
    );
    assert_ne!(export(&linked, "base", "copy").unwrap(), proof);
    let reordered = snapshot(&[importer(), base()]);
    assert_eq!(export(&reordered, "base", "id").unwrap(), proof);
    let mut unrelated = importer();
    unrelated.version += 1;
    let revised = snapshot(&[base(), unrelated]);
    assert_eq!(
        export_linked_theorem(&linked, "base", "id").unwrap(),
        export_linked_theorem(&revised, "base", "id").unwrap()
    );
    assert_eq!(
        check(&revised, "base", "id", &proof).unwrap_err(),
        B::IdentityMismatch
    );
    let mut changed = base();
    changed.items[8].name = "renamed_private".into();
    let revised = snapshot(&[changed, importer()]);
    assert_eq!(
        check(&revised, "base", "id", &proof).unwrap_err(),
        B::IdentityMismatch
    );
    assert_eq!(
        check(&snapshot(&[base()]), "base", "id", &proof).unwrap_err(),
        B::IdentityMismatch
    );
}

#[test]
fn bound_envelope_rejects_every_single_byte_mutation_and_truncation() {
    use lojban_proof::certificate::{
        export_bound_linked_theorem as export, verify_bound_linked_theorem as check,
        BoundLinkedCertificateError as B, MAX_LINKED_BOUND_BYTES,
    };
    let linked = snapshot(&[base(), importer()]);
    let proof = export(&linked, "user", "theorem").unwrap();
    for n in 0..proof.len() {
        assert!(
            check(&linked, "user", "theorem", &proof[..n]).is_err(),
            "prefix {n}"
        );
    }
    for n in 0..proof.len() {
        let mut changed = proof.clone();
        changed[n] ^= 1;
        assert!(
            check(&linked, "user", "theorem", &changed).is_err(),
            "byte {n}"
        );
    }
    for pos in [8, 12, 16, 20] {
        let mut changed = proof.clone();
        changed[pos..pos + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(
            check(&linked, "user", "theorem", &changed).unwrap_err(),
            B::Limit
        );
    }
    let mut trailing = proof.clone();
    trailing.push(0);
    assert_eq!(
        check(&linked, "user", "theorem", &trailing).unwrap_err(),
        B::Malformed
    );
    assert_eq!(
        check(
            &linked,
            "user",
            "theorem",
            &vec![0; MAX_LINKED_BOUND_BYTES + 1]
        )
        .unwrap_err(),
        B::Limit
    );
    let raw = export_linked_theorem(&linked, "user", "theorem").unwrap();
    assert_eq!(
        check(&linked, "user", "theorem", &raw).unwrap_err(),
        B::Malformed
    );
}

#[test]
fn bound_envelope_does_not_authorize_assumptions_or_alternate_proofs() {
    use lojban_proof::certificate::{
        export_bound_linked_theorem as export, verify_bound_linked_theorem as check,
        BoundLinkedCertificateError as B,
    };
    let linked = snapshot(&[base(), importer()]);
    assert_eq!(
        export(&linked, "base", "assumed_id"),
        Err(B::Certificate(E::Assumptions))
    );
    assert_eq!(
        export(&linked, "base", "private_id"),
        Err(B::Certificate(E::Private))
    );
    let mut proof = export(&linked, "user", "theorem").unwrap();
    let raw = export_linked_theorem(&linked, "base", "id").unwrap();
    let original_core_len = u32::from_le_bytes(proof[20..24].try_into().unwrap()) as usize;
    proof.truncate(proof.len() - original_core_len);
    proof[20..24].copy_from_slice(&(raw.len() as u32).to_le_bytes());
    proof.extend_from_slice(&raw);
    assert_eq!(
        check(&linked, "user", "theorem", &proof).unwrap_err(),
        B::Certificate(E::Mismatch)
    );
}

#[test]
fn bound_envelope_accepts_maximal_lock_and_names() {
    use lojban_proof::{
        certificate::{
            export_bound_linked_theorem as export, verify_bound_linked_theorem as check,
        },
        library::{MAX_LOCK_BYTES, MAX_MODULES, MAX_NAME_BYTES},
    };
    let mut target = base();
    target.name = "a".repeat(MAX_NAME_BYTES);
    target.items[1].name = "i".repeat(MAX_NAME_BYTES);
    let module = target.name.clone();
    let item = target.items[1].name.clone();
    let mut modules = vec![target];
    for i in 1..MAX_MODULES {
        modules.push(Module {
            name: format!("m{i:063}"),
            version: 1,
            imports: vec![],
            symbols: vec![],
            nodes: vec![],
            items: vec![],
        });
    }
    let linked = snapshot(&modules);
    let envelope = export(&linked, &module, &item).unwrap();
    assert_eq!(
        u32::from_le_bytes(envelope[8..12].try_into().unwrap()) as usize,
        MAX_LOCK_BYTES
    );
    assert_eq!(
        u32::from_le_bytes(envelope[12..16].try_into().unwrap()) as usize,
        MAX_NAME_BYTES
    );
    assert_eq!(
        u32::from_le_bytes(envelope[16..20].try_into().unwrap()) as usize,
        MAX_NAME_BYTES
    );
    assert!(check(&linked, &module, &item, &envelope).is_ok());
}
