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
