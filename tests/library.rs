use lojban_proof::dependent::{Declaration, Definition, Expr::*};
use lojban_proof::library::{
    self, encode, link, lock_entry, sha256, Error, Item, LockEntry, Module, Symbol,
};
use lojban_proof::trust::{self, Kind};

fn hex(h: [u8; 32]) -> String {
    h.iter().map(|b| format!("{b:02x}")).collect()
}

fn imported(module: &str, name: &str) -> Symbol {
    Symbol::Imported {
        module: module.into(),
        name: name.into(),
    }
}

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

/// P : Prop (a parameter) and id : P -> P := fun x => x.
fn logic() -> Module {
    Module {
        name: "logic".into(),
        version: 1,
        imports: vec![],
        symbols: vec![Symbol::Local(0)],
        nodes: vec![Sort(0), Global(0), Pi(1, 1), Var(0), Lam(1, 3)],
        items: vec![
            item("P", true, Declaration::Postulate { ty: 0 }),
            item("id", true, def(2, 4)),
        ],
    }
}

/// A module that restates logic.id under its own name.
fn user(name: &str, imports: &[&str]) -> Module {
    Module {
        name: name.into(),
        version: 1,
        imports: imports.iter().map(|s| s.to_string()).collect(),
        symbols: vec![imported("logic", "P"), imported("logic", "id")],
        nodes: vec![Global(0), Pi(0, 0), Global(1)],
        items: vec![item("same", true, def(1, 2))],
    }
}

fn lock(modules: &[Module]) -> Vec<LockEntry> {
    let mut l: Vec<_> = modules.iter().map(|m| lock_entry(m).unwrap()).collect();
    l.sort_by(|a, b| a.name.cmp(&b.name));
    l
}

#[test]
fn sha256_matches_fips_vectors() {
    assert_eq!(
        hex(sha256(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex(sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        hex(sha256(
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
        )),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        hex(sha256(&vec![b'a'; 1_000_000])),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
}

#[test]
fn diamond_links_once_in_dependency_order_with_trust_report() {
    let top = Module {
        name: "top".into(),
        version: 3,
        imports: vec!["left".into(), "right".into()],
        symbols: vec![imported("left", "same"), imported("right", "same")],
        nodes: vec![],
        items: vec![],
    };
    let modules = vec![
        top,
        user("right", &["logic"]),
        user("left", &["logic"]),
        logic(),
    ];
    let l = link(&modules, &lock(&modules)).unwrap();
    assert_eq!(l.order(), ["logic", "left", "right", "top"]);
    // logic precedes both users; top is last; each module appears once.
    let pos = |m: &str| l.order().iter().position(|x| x == m).unwrap();
    assert!(pos("logic") < pos("left") && pos("logic") < pos("right"));
    assert_eq!(pos("top"), 3);
    assert_eq!(l.names().len(), 4);
    let p = l.lookup("logic", "P").unwrap();
    let id = l.lookup("logic", "id").unwrap();
    let left = l.lookup("left", "same").unwrap();
    let e = &l.report().entries()[left];
    assert_eq!(e.kind, Kind::Theorem);
    assert_eq!(e.direct, vec![p.min(id), p.max(id)]);
    // The parameter stays visible through the import.
    assert_eq!(e.assumptions, vec![p]);
    assert_eq!(l.report().entries()[p].kind, Kind::Parameter);
    // The flattened environment is an ordinary kernel environment.
    trust::verify_claim(l.nodes(), l.declarations(), l.report().entries()).unwrap();
    assert_eq!(l.dependents("logic"), ["left", "right", "top"]);
    assert_eq!(l.dependents("left"), ["top"]);
    assert!(l.dependents("top").is_empty());
    // Supply order does not matter.
    let mut reversed = modules.clone();
    reversed.reverse();
    let r = link(&reversed, &lock(&reversed)).unwrap();
    assert_eq!(r.order(), l.order());
    assert_eq!(r.nodes(), l.nodes());
    assert_eq!(r.declarations(), l.declarations());
}

#[test]
fn lock_must_pin_exactly_the_supplied_content() {
    let modules = vec![logic(), user("app", &["logic"])];
    let good = lock(&modules);
    link(&modules, &good).unwrap();
    // Edited content under the same version: hash mismatch.
    let mut edited = modules.clone();
    edited[0].items[1].public = false;
    assert_eq!(
        link(&edited, &good).unwrap_err(),
        Error::LockMismatch("logic".into())
    );
    // A bumped version with an old lock.
    let mut bumped = modules.clone();
    bumped[0].version = 2;
    assert_eq!(
        link(&bumped, &good).unwrap_err(),
        Error::LockMismatch("logic".into())
    );
    // A tampered hash byte.
    let mut tampered = good.clone();
    tampered[1].hash[31] ^= 1;
    assert_eq!(
        link(&modules, &tampered).unwrap_err(),
        Error::LockMismatch("logic".into())
    );
    // Missing and extra entries.
    assert_eq!(
        link(&modules, &good[1..]).unwrap_err(),
        Error::Unlocked("app".into())
    );
    let mut extra = good.clone();
    extra.push(LockEntry {
        name: "zzz".into(),
        version: 1,
        hash: [0; 32],
    });
    assert_eq!(
        link(&modules, &extra).unwrap_err(),
        Error::StaleLock("zzz".into())
    );
    // Unsorted lock is malformed, not silently accepted.
    let mut unsorted = good.clone();
    unsorted.reverse();
    assert_eq!(link(&modules, &unsorted).unwrap_err(), Error::Malformed);
}

#[test]
fn conflicting_copies_and_bad_imports_are_rejected() {
    let mut other = logic();
    other.version = 2;
    let both = vec![logic(), other];
    assert_eq!(
        link(&both, &[]).unwrap_err(),
        Error::VersionConflict("logic".into())
    );
    let mut changed = logic();
    changed.items[0].public = false;
    assert_eq!(
        link(&[logic(), changed], &[]).unwrap_err(),
        Error::ContentConflict("logic".into())
    );
    assert_eq!(
        link(&[logic(), logic()], &[]).unwrap_err(),
        Error::DuplicateModule("logic".into())
    );
    let lone = vec![user("app", &["logic"])];
    assert_eq!(
        link(&lone, &lock(&lone)).unwrap_err(),
        Error::UnknownModule("logic".into())
    );
    // A symbol into a module that is not a direct import.
    let indirect = vec![logic(), user("app", &[])];
    assert_eq!(
        link(&indirect, &lock(&indirect)).unwrap_err(),
        Error::NotImported("logic.P".into())
    );
    let mut missing = user("app", &["logic"]);
    missing.symbols[1] = imported("logic", "nope");
    let m = vec![logic(), missing];
    assert_eq!(
        link(&m, &lock(&m)).unwrap_err(),
        Error::UnknownName("logic.nope".into())
    );
    let mut private = logic();
    private.items[1].public = false;
    let m = vec![private, user("app", &["logic"])];
    assert_eq!(
        link(&m, &lock(&m)).unwrap_err(),
        Error::Private("logic.id".into())
    );
    let mut dup = logic();
    dup.items[1].name = "P".into();
    let m = vec![dup];
    assert_eq!(
        link(&m, &lock(&m)).unwrap_err(),
        Error::DuplicateName("logic.P".into())
    );
}

#[test]
fn cycles_are_rejected() {
    let mut a = user("a", &["b", "logic"]);
    a.symbols.clear();
    a.nodes.clear();
    a.items.clear();
    let mut b = a.clone();
    b.name = "b".into();
    b.imports = vec!["a".into()];
    let m = vec![logic(), a.clone(), b];
    assert!(matches!(link(&m, &lock(&m)).unwrap_err(), Error::Cycle(_)));
    let mut own = a;
    own.imports = vec!["a".into()];
    assert_eq!(encode(&own).unwrap_err(), Error::Malformed);
}

#[test]
fn malformed_modules_and_kernel_rejections() {
    let mut bad = logic();
    bad.imports = vec!["z".into(), "a".into()];
    assert_eq!(encode(&bad).unwrap_err(), Error::Malformed);
    let mut bad = logic();
    bad.name = "has space".into();
    assert_eq!(encode(&bad).unwrap_err(), Error::Malformed);
    let mut bad = logic();
    bad.name = "x".repeat(library::MAX_NAME_BYTES + 1);
    assert_eq!(encode(&bad).unwrap_err(), Error::Malformed);
    let mut bad = logic();
    bad.nodes[1] = Global(5);
    assert_eq!(encode(&bad).unwrap_err(), Error::Malformed);
    let mut bad = logic();
    bad.nodes[2] = Pi(1, 2);
    assert_eq!(encode(&bad).unwrap_err(), Error::Malformed);
    let mut bad = logic();
    bad.symbols[0] = Symbol::Local(9);
    assert_eq!(encode(&bad).unwrap_err(), Error::Malformed);
    // A local symbol to the item itself is a forward reference: kernel error.
    let mut selfref = logic();
    selfref.symbols.push(Symbol::Local(1));
    selfref.nodes.push(Global(1));
    selfref.items[1].declaration = def(2, 5);
    let m = vec![selfref];
    assert!(matches!(link(&m, &lock(&m)).unwrap_err(), Error::Kernel(_)));
    // A definition whose value does not have its type.
    let mut wrong = logic();
    wrong.items[1].declaration = def(2, 1);
    let m = vec![wrong];
    assert!(matches!(link(&m, &lock(&m)).unwrap_err(), Error::Kernel(_)));
    // An imported item with the wrong type for the importer's claim.
    let mut liar = user("app", &["logic"]);
    liar.nodes = vec![Global(0), Pi(0, 0), Global(0)];
    let m = vec![logic(), liar];
    assert!(matches!(link(&m, &lock(&m)).unwrap_err(), Error::Kernel(_)));
}

#[test]
fn encoding_is_injective_on_visible_fields() {
    let base = encode(&logic()).unwrap();
    let mut variants = Vec::new();
    let mut m = logic();
    m.version = 2;
    variants.push(m);
    let mut m = logic();
    m.items[0].name = "Q".into();
    variants.push(m);
    let mut m = logic();
    m.items[0].public = false;
    variants.push(m);
    let mut m = logic();
    m.nodes[0] = Sort(1);
    variants.push(m);
    let mut m = logic();
    m.items[0].declaration = def(0, 0);
    variants.push(m);
    for v in variants {
        assert_ne!(encode(&v).unwrap(), base, "{v:?}");
        assert_ne!(lock_entry(&v).unwrap().hash, sha256(&base));
    }
}

#[test]
fn a_changed_declaration_needs_a_new_link() {
    let m = vec![logic()];
    let l = link(&m, &lock(&m)).unwrap();
    let id = l.lookup("logic", "id").unwrap();
    assert_eq!(l.report().entries()[id].kind, Kind::Theorem);
    assert!(l.names()[id].public);
    // The snapshot cannot be edited (see the compile_fail doctest on
    // Linked); an edited module is a new module with a new hash.
    let mut edited = logic();
    edited.items[1].declaration = Declaration::Postulate { ty: 2 };
    assert_eq!(
        link(&[edited.clone()], &lock(&m)).unwrap_err(),
        Error::LockMismatch("logic".into())
    );
    let e = vec![edited];
    let relinked = link(&e, &lock(&e)).unwrap();
    assert_eq!(relinked.report().entries()[id].kind, Kind::Axiom);
}

#[test]
fn aggregate_budgets_are_checked_before_encoding() {
    use library::{MAX_TOTAL_NODES, MAX_TOTAL_SYMBOLS};
    let filler = |name: &str, nodes: usize| Module {
        name: name.into(),
        version: 1,
        imports: vec![],
        symbols: vec![],
        nodes: vec![Sort(0); nodes],
        items: vec![],
    };
    // Exactly at the kernel's node bound across two modules: accepted.
    let used = logic().nodes.len();
    let m = vec![logic(), filler("fill", MAX_TOTAL_NODES - used)];
    link(&m, &lock(&m)).unwrap();
    // One more node anywhere is a limit, with no lock needed to see it.
    let m = vec![logic(), filler("fill", MAX_TOTAL_NODES - used + 1)];
    assert_eq!(link(&m, &[]).unwrap_err(), Error::Limit);
    assert_eq!(
        encode(&filler("big", MAX_TOTAL_NODES + 1)).unwrap_err(),
        Error::Limit
    );
    // Unused symbols count too.
    let mut many = logic();
    many.symbols = vec![Symbol::Local(0); MAX_TOTAL_SYMBOLS];
    let m = vec![many.clone()];
    link(&m, &lock(&m)).unwrap();
    many.symbols.push(Symbol::Local(0));
    assert_eq!(link(&[many.clone()], &[]).unwrap_err(), Error::Limit);
    assert_eq!(encode(&many).unwrap_err(), Error::Limit);
    let mut split = logic();
    split.symbols = vec![Symbol::Local(0); MAX_TOTAL_SYMBOLS];
    let mut other = user("app", &["logic"]);
    other.symbols.push(Symbol::Local(0));
    assert_eq!(link(&[split, other], &[]).unwrap_err(), Error::Limit);
    let mut wide = logic();
    wide.imports = (0..=library::MAX_MODULES)
        .map(|i| format!("m{i:04}"))
        .collect();
    assert_eq!(link(&[wide], &[]).unwrap_err(), Error::Limit);
}

#[test]
fn item_budget_and_lock_identity() {
    use library::MAX_TOTAL_ITEMS;
    let postulates = |name: &str, n: usize| Module {
        name: name.into(),
        version: 1,
        imports: vec![],
        symbols: vec![],
        nodes: vec![Sort(0)],
        items: (0..n)
            .map(|i| item(&format!("p{i}"), false, Declaration::Postulate { ty: 0 }))
            .collect(),
    };
    let used = logic().items.len();
    let m = vec![logic(), postulates("many", MAX_TOTAL_ITEMS - used)];
    let l = link(&m, &lock(&m)).unwrap();
    assert_eq!(l.declarations().len(), MAX_TOTAL_ITEMS);
    assert_eq!(l.lock(), lock(&m).as_slice());
    let m = vec![logic(), postulates("many", MAX_TOTAL_ITEMS - used + 1)];
    assert_eq!(link(&m, &[]).unwrap_err(), Error::Limit);
    // An invalid lock name is malformed before it is compared.
    let bad = vec![LockEntry {
        name: "bad name".into(),
        version: 1,
        hash: [0; 32],
    }];
    assert_eq!(link(&[logic()], &bad).unwrap_err(), Error::Malformed);
    let mut unnamed = logic();
    unnamed.name = String::new();
    assert_eq!(lock_entry(&unnamed).unwrap_err(), Error::Malformed);
}

#[test]
fn module_and_lock_files_round_trip_and_link_from_another_directory() {
    use library::{decode, decode_lock, encode_lock, link_bytes};
    let modules = vec![logic(), user("app", &["logic"])];
    let l = lock(&modules);
    let dir = fresh_dir();
    let a = dir.join("a");
    let b = dir.join("b");
    std::fs::create_dir_all(&a).unwrap();
    std::fs::create_dir_all(&b).unwrap();
    for m in &modules {
        std::fs::write(a.join(format!("{}.lpm", m.name)), encode(m).unwrap()).unwrap();
    }
    std::fs::write(a.join("lock.lpl"), encode_lock(&l).unwrap()).unwrap();
    // Copy to another directory and link only from the bytes there.
    for f in ["logic.lpm", "app.lpm", "lock.lpl"] {
        std::fs::copy(a.join(f), b.join(f)).unwrap();
    }
    let read = |f: &str| std::fs::read(b.join(f)).unwrap();
    let (logic_bytes, app_bytes) = (read("logic.lpm"), read("app.lpm"));
    let from_files = link_bytes(&[&app_bytes, &logic_bytes], &read("lock.lpl")).unwrap();
    let in_memory = link(&modules, &l).unwrap();
    assert_eq!(from_files.declarations(), in_memory.declarations());
    assert_eq!(from_files.nodes(), in_memory.nodes());
    assert_eq!(from_files.names(), in_memory.names());
    assert_eq!(from_files.lock(), in_memory.lock());
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(decode(&logic_bytes).unwrap(), logic());
    assert_eq!(decode_lock(&encode_lock(&l).unwrap()).unwrap(), l);
    // A changed byte in a module file no longer matches the lock.
    let mut edited = logic_bytes.clone();
    let at = edited.len() - 10; // public flag of the last item (a definition)
    assert_eq!(edited[at], 1);
    edited[at] = 0;
    assert_eq!(
        link_bytes(&[&edited, &app_bytes], &encode_lock(&l).unwrap()).unwrap_err(),
        Error::LockMismatch("logic".into())
    );
}

#[test]
fn untrusted_bytes_are_rejected_without_large_allocation() {
    use library::{decode, decode_lock, encode_lock, MAX_LOCK_BYTES, MAX_MODULE_BYTES};
    let good = encode(&logic()).unwrap();
    // Every strict prefix and any trailing byte.
    for n in 0..good.len() {
        assert!(decode(&good[..n]).is_err(), "prefix {n}");
    }
    let mut longer = good.clone();
    longer.push(0);
    assert_eq!(decode(&longer).unwrap_err(), Error::Malformed);
    // Wrong magic.
    let mut bad = good.clone();
    bad[7] = b'2';
    assert_eq!(decode(&bad).unwrap_err(), Error::Malformed);
    // A huge name length or count is refused before allocating.
    let mut bad = good.clone();
    bad[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(decode(&bad).unwrap_err(), Error::Malformed);
    let name_end = 8 + 4 + "logic".len();
    let imports_at = name_end + 4;
    let mut bad = good.clone();
    bad[imports_at..imports_at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(decode(&bad).unwrap_err(), Error::Limit);
    // A name that is not UTF-8, or has a forbidden byte.
    let mut bad = good.clone();
    bad[12] = 0xff;
    assert_eq!(decode(&bad).unwrap_err(), Error::Malformed);
    let mut bad = good.clone();
    bad[12] = b' ';
    assert_eq!(decode(&bad).unwrap_err(), Error::Malformed);
    // Unknown symbol tag (the first symbol follows the empty import list).
    let mut bad = good.clone();
    bad[imports_at + 8] = 7;
    assert_eq!(decode(&bad).unwrap_err(), Error::Malformed);
    // Oversized inputs are refused before parsing.
    assert_eq!(
        decode(&vec![0; MAX_MODULE_BYTES + 1]).unwrap_err(),
        Error::Limit
    );
    assert_eq!(
        decode_lock(&vec![0; MAX_LOCK_BYTES + 1]).unwrap_err(),
        Error::Limit
    );
    // A lock file must be canonical: unsorted entries are rejected.
    let modules = vec![logic(), user("app", &["logic"])];
    let l = lock(&modules);
    let bytes = encode_lock(&l).unwrap();
    for n in 0..bytes.len() {
        assert!(decode_lock(&bytes[..n]).is_err(), "lock prefix {n}");
    }
    let mut swapped = l.clone();
    swapped.swap(0, 1);
    assert_eq!(encode_lock(&swapped).unwrap_err(), Error::Malformed);
    let mut forged = b"LPLOCK01".to_vec();
    forged.extend_from_slice(&2u32.to_le_bytes());
    for e in [&l[1], &l[0]] {
        forged.extend_from_slice(&(e.name.len() as u32).to_le_bytes());
        forged.extend_from_slice(e.name.as_bytes());
        forged.extend_from_slice(&e.version.to_le_bytes());
        forged.extend_from_slice(&e.hash);
    }
    assert_eq!(decode_lock(&forged).unwrap_err(), Error::Malformed);
    // The maximal module encodings fit the declared byte bound.
    let mut big = logic();
    big.name = "m".repeat(library::MAX_NAME_BYTES);
    assert!(encode(&big).unwrap().len() <= MAX_MODULE_BYTES);
}

#[test]
fn every_single_byte_change_is_rejected_or_changes_the_hash() {
    use library::decode;
    let good = encode(&user("app", &["logic"])).unwrap();
    let hash = sha256(&good);
    for i in 0..good.len() {
        for delta in [1u8, 0x80] {
            let mut b = good.clone();
            b[i] = b[i].wrapping_add(delta);
            if let Ok(m) = decode(&b) {
                assert_ne!(lock_entry(&m).unwrap().hash, hash, "byte {i}");
                assert_eq!(encode(&m).unwrap(), b);
            }
        }
    }
}

/// A new, empty temporary directory that did not exist before.
fn fresh_dir() -> std::path::PathBuf {
    let base = std::env::temp_dir();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    for n in 0..1000 {
        let dir = base.join(format!("lp-library-{}-{nanos}-{n}", std::process::id()));
        if std::fs::create_dir(&dir).is_ok() {
            return dir;
        }
    }
    panic!("no fresh temporary directory");
}

#[test]
fn byte_bounds_are_exact_and_a_near_limit_module_round_trips() {
    use library::{
        decode, MAX_LOCK_BYTES, MAX_MODULES, MAX_MODULE_BYTES, MAX_NAME_BYTES, MAX_TOTAL_ITEMS,
        MAX_TOTAL_NODES, MAX_TOTAL_SYMBOLS,
    };
    assert_eq!(MAX_MODULE_BYTES, 935_008);
    assert_eq!(MAX_LOCK_BYTES, 26_636);
    let long = |p: &str, i: usize| format!("{p}{i:0w$}", w = MAX_NAME_BYTES - p.len());
    // Every field at its largest: only node 0 cannot be a two-child node.
    let m = Module {
        name: long("z", 0),
        version: u32::MAX,
        imports: (0..MAX_MODULES).map(|i| long("i", i)).collect(),
        symbols: (0..MAX_TOTAL_SYMBOLS)
            .map(|i| Symbol::Imported {
                module: long("i", i % MAX_MODULES),
                name: long("n", i),
            })
            .collect(),
        nodes: std::iter::once(Sort(0))
            .chain((1..MAX_TOTAL_NODES).map(|i| App(i - 1, i - 1)))
            .collect(),
        items: (0..MAX_TOTAL_ITEMS)
            .map(|i| item(&long("x", i), true, def(0, 0)))
            .collect(),
    };
    let bytes = encode(&m).unwrap();
    assert_eq!(bytes.len(), MAX_MODULE_BYTES - 4);
    assert_eq!(decode(&bytes).unwrap(), m);
}

#[test]
fn counts_need_room_for_their_records() {
    use library::decode;
    // An empty module claiming 4096 nodes with no bytes left for them.
    let mut m = logic();
    m.symbols.clear();
    m.nodes.clear();
    m.items.clear();
    let mut bytes = encode(&m).unwrap();
    let nodes_at = bytes.len() - 8;
    bytes[nodes_at..nodes_at + 4].copy_from_slice(&4096u32.to_le_bytes());
    assert_eq!(decode(&bytes).unwrap_err(), Error::Malformed);
    bytes[nodes_at..nodes_at + 4].copy_from_slice(&4097u32.to_le_bytes());
    assert_eq!(decode(&bytes).unwrap_err(), Error::Limit);
}

#[test]
fn link_bytes_enforces_aggregate_budgets_and_module_count() {
    use library::{encode_lock, link_bytes, MAX_MODULES, MAX_TOTAL_NODES};
    let filler = |name: &str, nodes: usize| Module {
        name: name.into(),
        version: 1,
        imports: vec![],
        symbols: vec![],
        nodes: vec![Sort(0); nodes],
        items: vec![],
    };
    let half = MAX_TOTAL_NODES / 2;
    let fits = vec![filler("a", half), filler("b", half)];
    let lock_fits = encode_lock(&lock(&fits)).unwrap();
    let enc: Vec<Vec<u8>> = fits.iter().map(|m| encode(m).unwrap()).collect();
    let refs: Vec<&[u8]> = enc.iter().map(Vec::as_slice).collect();
    link_bytes(&refs, &lock_fits).unwrap();
    // Each module is within bounds alone; together they are one over.
    let over = vec![filler("a", half), filler("b", half + 1)];
    let enc: Vec<Vec<u8>> = over.iter().map(|m| encode(m).unwrap()).collect();
    let refs: Vec<&[u8]> = enc.iter().map(Vec::as_slice).collect();
    let lock_over = encode_lock(&lock(&over)).unwrap();
    assert_eq!(link_bytes(&refs, &lock_over).unwrap_err(), Error::Limit);
    let one = encode(&filler("a", 1)).unwrap();
    let many = vec![one.as_slice(); MAX_MODULES + 1];
    assert_eq!(link_bytes(&many, &lock_fits).unwrap_err(), Error::Limit);
}

#[test]
fn lock_files_reject_trailing_bytes_and_every_mutation_is_caught() {
    use library::{decode_lock, encode_lock};
    let modules = vec![logic(), user("app", &["logic"])];
    let l = lock(&modules);
    let bytes = encode_lock(&l).unwrap();
    let mut longer = bytes.clone();
    longer.push(0);
    assert_eq!(decode_lock(&longer).unwrap_err(), Error::Malformed);
    for i in 0..bytes.len() {
        let mut b = bytes.clone();
        b[i] ^= 1;
        match decode_lock(&b) {
            Err(_) => {}
            Ok(other) => {
                assert_ne!(other, l, "byte {i}");
                // A changed entry no longer links the original modules.
                assert!(link(&modules, &other).is_err(), "byte {i}");
            }
        }
    }
}

#[test]
fn files_are_read_with_bounded_reads_and_appended_bytes_are_rejected() {
    use library::{encode_lock, link_files, read_bounded, MAX_LOCK_BYTES};
    let dir = fresh_dir();
    let modules = vec![logic(), user("app", &["logic"])];
    let logic_path = dir.join("logic.lpm");
    let app_path = dir.join("app.lpm");
    let lock_path = dir.join("lock.lpl");
    std::fs::write(&logic_path, encode(&modules[0]).unwrap()).unwrap();
    std::fs::write(&app_path, encode(&modules[1]).unwrap()).unwrap();
    let lock_bytes = encode_lock(&lock(&modules)).unwrap();
    std::fs::write(&lock_path, &lock_bytes).unwrap();
    let l = link_files(&[&app_path, &logic_path], &lock_path).unwrap();
    assert_eq!(
        l.declarations(),
        link(&modules, &lock(&modules)).unwrap().declarations()
    );
    // Exactly at the cap is read; one byte more is a limit, not a prefix.
    let n = lock_bytes.len();
    assert_eq!(read_bounded(&lock_path, n).unwrap(), lock_bytes);
    assert_eq!(read_bounded(&lock_path, n - 1).unwrap_err(), Error::Limit);
    // A genuinely maximal canonical lock (256 entries, 64-byte names) is
    // read and decoded at the cap; one appended byte is a limit, never a
    // truncation back to the valid prefix.
    let max_lock: Vec<LockEntry> = (0..library::MAX_MODULES)
        .map(|i| LockEntry {
            name: format!("m{i:063}"),
            version: u32::MAX,
            hash: [0xab; 32],
        })
        .collect();
    let max_bytes = encode_lock(&max_lock).unwrap();
    assert_eq!(max_bytes.len(), MAX_LOCK_BYTES);
    let big = dir.join("max.lpl");
    std::fs::write(&big, &max_bytes).unwrap();
    let read = read_bounded(&big, MAX_LOCK_BYTES).unwrap();
    assert_eq!(library::decode_lock(&read).unwrap(), max_lock);
    let mut appended = max_bytes.clone();
    appended.push(0);
    std::fs::write(&big, &appended).unwrap();
    assert_eq!(
        read_bounded(&big, MAX_LOCK_BYTES).unwrap_err(),
        Error::Limit
    );
    assert_eq!(
        link_files(&[&app_path, &logic_path], &big).unwrap_err(),
        Error::Limit
    );
    // Caps at the edges.
    let empty = dir.join("empty");
    std::fs::write(&empty, b"").unwrap();
    assert_eq!(read_bounded(&empty, 0).unwrap(), Vec::<u8>::new());
    assert_eq!(read_bounded(&lock_path, 0).unwrap_err(), Error::Limit);
    if usize::BITS >= 64 {
        assert_eq!(
            read_bounded(&lock_path, usize::MAX).unwrap_err(),
            Error::Limit
        );
    }
    // Appended bytes within the cap are rejected by the decoder.
    let mut longer = lock_bytes.clone();
    longer.push(0);
    std::fs::write(&lock_path, &longer).unwrap();
    assert_eq!(
        link_files(&[&app_path, &logic_path], &lock_path).unwrap_err(),
        Error::Malformed
    );
    assert_eq!(
        link_files(&[&dir.join("missing.lpm")], &lock_path).unwrap_err(),
        Error::Malformed
    );
    std::fs::write(&lock_path, &lock_bytes).unwrap();
    assert_eq!(
        link_files(&[&dir.join("missing.lpm")], &lock_path).unwrap_err(),
        Error::Io
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn linked_theorem_index_matches_structure_and_keeps_trust_and_visibility() {
    let mut base = logic();
    // Add a definitionally equal but structurally distinct type.
    base.symbols.push(Symbol::Local(2));
    base.nodes.extend([Global(1), Pi(5, 5), Lam(5, 3)]);
    base.items.extend([
        item("alias", true, def(0, 1)),
        item("alias_id", true, def(6, 7)),
        item("private_id", false, def(2, 4)),
        item("axiom", true, Declaration::Postulate { ty: 2 }),
    ]);
    // Same source-level name and shape, but the proposition is a
    // distinct global declaration in a different module.
    let mut other = logic();
    other.name = "other".into();
    let mut modules = vec![
        user("right", &["logic"]),
        other,
        base,
        user("left", &["logic"]),
    ];
    let l = link(&modules, &lock(&modules)).unwrap();
    let index = l.theorem_index();
    assert_eq!(index.lock(), l.lock());
    let p = l.lookup("logic", "P").unwrap();
    let id = l.lookup("logic", "id").unwrap();
    let alias_id = l.lookup("logic", "alias_id").unwrap();
    let private_id = l.lookup("logic", "private_id").unwrap();
    let axiom = l.lookup("logic", "axiom").unwrap();
    let other_id = l.lookup("other", "id").unwrap();
    let expected = vec![
        id,
        l.lookup("left", "same").unwrap(),
        l.lookup("right", "same").unwrap(),
    ];
    // Independent arenas duplicate the same Pi expression; canonical
    // structural classes must match them despite different raw IDs.
    assert_ne!(
        l.declarations()[id].ty(),
        l.declarations()[expected[1]].ty()
    );
    for query in [id, private_id, axiom] {
        let matches = index.matching_theorems(query).unwrap();
        assert_eq!(
            matches.iter().map(|c| c.ordinal).collect::<Vec<_>>(),
            expected
        );
        for candidate in matches {
            assert!(candidate.name.public);
            assert_eq!(candidate.trust.kind, Kind::Theorem);
            assert_eq!(candidate.trust.assumptions, vec![p]);
            assert_eq!(candidate.trust, &l.report().entries()[candidate.ordinal]);
        }
    }
    for query in [alias_id, other_id] {
        let matches = index.matching_theorems(query).unwrap();
        assert_eq!(matches.len(), 1);
        assert_eq!(matches[0].ordinal, query);
    }
    assert!(index.matching_theorems(p).unwrap().is_empty());
    assert_eq!(index.matching_theorems(usize::MAX), Err(Error::Malformed));
    assert_eq!(index.find_theorem("logic", "id").unwrap().ordinal, id);
    for name in ["P", "alias", "private_id", "axiom", "missing"] {
        assert!(index.find_theorem("logic", name).is_none());
    }
    assert!(index.find_theorem("missing", "id").is_none());

    // Link order, candidate order and trust are independent of module
    // input order. The index is rebuilt against the second snapshot.
    modules.reverse();
    let reversed = link(&modules, &lock(&modules)).unwrap();
    assert_eq!(
        reversed.theorem_index().matching_theorems(id).unwrap(),
        index.matching_theorems(id).unwrap()
    );
}

#[test]
fn theorem_index_is_empty_for_an_empty_link() {
    let l = link(&[], &[]).unwrap();
    let index = l.theorem_index();
    assert!(index.lock().is_empty());
    assert!(index.find_theorem("logic", "id").is_none());
    assert_eq!(index.matching_theorems(0), Err(Error::Malformed));
}

#[test]
fn external_goal_search_resolves_names_and_checks_the_proposition() {
    let mut base = logic();
    base.items.push(item("private", false, def(2, 4)));
    let mut other = logic();
    other.name = "other".into();
    let modules = [user("client", &["logic"]), other, base];
    let l = link(&modules, &lock(&modules)).unwrap();
    let index = l.theorem_index();
    let id = l.lookup("logic", "id").unwrap();
    let client = l.lookup("client", "same").unwrap();
    let p = l.lookup("logic", "P").unwrap();
    // Two symbol slots resolve to the same qualified global.
    let symbols = [("logic", "P"), ("logic", "P")];
    let nodes = [Global(0), Global(1), Pi(0, 1)];
    let matches = index.matching_goal(&symbols, &nodes, 2).unwrap();
    assert_eq!(
        matches.iter().map(|c| c.ordinal).collect::<Vec<_>>(),
        vec![id, client]
    );
    assert!(matches.iter().all(|c| c.trust.assumptions == [p]));
    assert_eq!(matches, index.matching_theorems(id).unwrap());
    // Identical spelling in a different module is a different global.
    let other_matches = index
        .matching_goal(&[("other", "P")], &[Global(0), Pi(0, 0)], 1)
        .unwrap();
    assert_eq!(other_matches.len(), 1);
    assert_eq!(other_matches[0].name.module, "other");
    // Well-typed but structurally new proposition: not a proof of absence.
    let different = [Global(0), Pi(0, 0), Pi(1, 0)];
    assert!(index
        .matching_goal(&[("logic", "P")], &different, 2)
        .unwrap()
        .is_empty());
    assert_eq!(
        index.matching_goal(&[("logic", "private")], &[Global(0)], 0),
        Err(Error::Private("logic.private".into()))
    );
    assert_eq!(
        index.matching_goal(&[("logic", "missing")], &[Global(0)], 0),
        Err(Error::UnknownName("logic.missing".into()))
    );
    assert_eq!(
        index.matching_goal(&[], &[Global(0)], 0),
        Err(Error::Malformed)
    );
    assert_eq!(
        index.matching_goal(&[], &[Pi(0, 0)], 0),
        Err(Error::Malformed)
    );
    assert_eq!(index.matching_goal(&[], &[], 0), Err(Error::Malformed));
    assert!(matches!(
        index.matching_goal(&[], &[Sort(0)], 0),
        Err(Error::Kernel(_))
    ));
    assert!(matches!(
        index.matching_goal(&[], &[Var(0)], 0),
        Err(Error::Kernel(_))
    ));
    assert_eq!(
        index.matching_goal(&[], &vec![Sort(0); library::MAX_TOTAL_NODES], 0),
        Err(Error::Limit)
    );
    // Validate even unused symbol entries.
    let goal = [Global(0), Pi(0, 0)];
    assert_eq!(
        index.matching_goal(&[("logic", "P"), ("logic", "private")], &goal, 1),
        Err(Error::Private("logic.private".into()))
    );
    assert_eq!(
        index.matching_goal(&[("logic", "P"), ("logic", "missing")], &goal, 1),
        Err(Error::UnknownName("logic.missing".into()))
    );
    assert_eq!(
        index.matching_goal(&[("logic", "P"), ("bad/name", "P")], &goal, 1),
        Err(Error::Malformed)
    );
    // Queries cannot change the checked environment, report or lock.
    assert_eq!(index.lock(), l.lock());
    assert_eq!(index.matching_theorems(id).unwrap(), matches);
}

#[test]
fn external_goal_search_handles_bound_variables_and_empty_library() {
    // forall P : Prop, P -> P
    let m = Module {
        name: "closed".into(),
        version: 1,
        imports: vec![],
        symbols: vec![],
        nodes: vec![
            Sort(0),
            Var(0),
            Var(1),
            Pi(1, 2),
            Pi(0, 3),
            Lam(1, 1),
            Lam(0, 5),
        ],
        items: vec![item("id", true, def(4, 6))],
    };
    let modules = [m];
    let l = link(&modules, &lock(&modules)).unwrap();
    let goal = [Sort(0), Var(0), Var(1), Pi(1, 2), Pi(0, 3)];
    let matches = l.theorem_index().matching_goal(&[], &goal, 4).unwrap();
    assert_eq!(matches.len(), 1);
    assert_eq!(matches[0].name.item, "id");
    assert!(matches[0].trust.assumptions.is_empty());

    let empty = link(&[], &[]).unwrap();
    assert!(empty
        .theorem_index()
        .matching_goal(&[], &goal, 4)
        .unwrap()
        .is_empty());
}

#[test]
fn external_goal_search_reserves_exact_kernel_node_capacity() {
    let l = link(&[], &[]).unwrap();
    let index = l.theorem_index();
    let mut goal = vec![Sort(0), Var(0), Var(1), Pi(1, 2), Pi(0, 3)];
    goal.resize(library::MAX_TOTAL_NODES - 1, Sort(0));
    assert!(index.matching_goal(&[], &goal, 4).unwrap().is_empty());
    goal.push(Sort(0));
    assert_eq!(index.matching_goal(&[], &goal, 4), Err(Error::Limit));
}

#[test]
fn external_goal_search_reserves_exact_kernel_declaration_capacity() {
    let mut m = Module {
        name: "capacity".into(),
        version: 1,
        imports: vec![],
        symbols: vec![],
        nodes: vec![Sort(0)],
        items: (0..library::MAX_TOTAL_ITEMS - 1)
            .map(|i| item(&format!("p{i}"), true, Declaration::Postulate { ty: 0 }))
            .collect(),
    };
    let goal = [Sort(0), Var(0), Var(1), Pi(1, 2), Pi(0, 3)];
    let modules = std::slice::from_ref(&m);
    let l = link(modules, &lock(modules)).unwrap();
    assert!(l
        .theorem_index()
        .matching_goal(&[], &goal, 4)
        .unwrap()
        .is_empty());
    m.items
        .push(item("last", true, Declaration::Postulate { ty: 0 }));
    let modules = [m];
    let full = link(&modules, &lock(&modules)).unwrap();
    assert_eq!(
        full.theorem_index().matching_goal(&[], &goal, 4),
        Err(Error::Limit)
    );
}

fn polymorphic_identity() -> Module {
    Module {
        name: "poly".into(),
        version: 1,
        imports: vec![],
        symbols: vec![],
        nodes: vec![
            Sort(0),
            Var(0),
            Var(1),
            Pi(1, 2),
            Pi(0, 3),
            Lam(1, 1),
            Lam(0, 5),
        ],
        items: vec![
            item("id", true, def(4, 6)),
            item("hidden", false, def(4, 6)),
        ],
    }
}

#[test]
fn checked_application_instantiates_dependent_theorem_and_audits_arguments() {
    let mut base = logic();
    base.items
        .push(item("h", true, Declaration::Postulate { ty: 1 }));
    base.items
        .push(item("Q", true, Declaration::Postulate { ty: 0 }));
    let modules = [base, polymorphic_identity()];
    let l = link(&modules, &lock(&modules)).unwrap();
    let p = l.lookup("logic", "P").unwrap();
    let h = l.lookup("logic", "h").unwrap();
    let id = l.lookup("poly", "id").unwrap();
    assert!(l.report().is_closed(id).unwrap());
    let symbols = [("logic", "P"), ("logic", "h"), ("logic", "Q")];
    let nodes = [Global(0), Global(1), Global(2), Pi(0, 0)];
    let partial = l
        .apply_theorem(("poly", "id"), &symbols, &nodes, 3, &[0])
        .unwrap();
    assert_eq!(
        partial.report().entries()[partial.ordinal()].assumptions,
        [p]
    );
    let full = l
        .apply_theorem(("poly", "id"), &symbols, &nodes, 0, &[0, 1])
        .unwrap();
    let entry = &full.report().entries()[full.ordinal()];
    assert_eq!(entry.kind, Kind::Theorem);
    assert_eq!(entry.assumptions, [p, h]);
    assert_eq!(entry.direct, [p, h, id]);
    assert_eq!(full.theorem().item, "id");
    assert_eq!(full.library().lock(), l.lock());
    assert_eq!(full.ordinal(), l.declarations().len());
    assert_eq!(&full.declarations()[..full.ordinal()], l.declarations());
    trust::verify_claim(full.nodes(), full.declarations(), full.report().entries()).unwrap();
    assert!(matches!(
        l.apply_theorem(("poly", "id"), &symbols, &nodes, 2, &[0, 1]),
        Err(Error::Kernel(_))
    ));
    assert!(matches!(
        l.apply_theorem(("poly", "id"), &symbols, &nodes, 0, &[2, 1]),
        Err(Error::Kernel(_))
    ));
    assert!(matches!(
        l.apply_theorem(("poly", "id"), &symbols, &nodes, 0, &[0, 1, 1]),
        Err(Error::Kernel(_))
    ));
    assert!(matches!(
        l.apply_theorem(("poly", "id"), &symbols, &nodes, 0, &[0]),
        Err(Error::Kernel(_))
    ));
}

#[test]
fn checked_application_uses_conversion_and_rejects_forged_or_inaccessible_inputs() {
    let mut base = logic();
    base.items.push(item("alias", true, def(0, 1)));
    base.items
        .push(item("axiom", true, Declaration::Postulate { ty: 2 }));
    let modules = [base, polymorphic_identity()];
    let l = link(&modules, &lock(&modules)).unwrap();
    let nodes = [Global(0), Pi(0, 0)];
    let symbols = [("logic", "alias")];
    // Goal mentions a transparent alias, not the structural type of logic.id.
    assert!(l
        .theorem_index()
        .matching_goal(&symbols, &nodes, 1)
        .unwrap()
        .is_empty());
    let applied = l
        .apply_theorem(("logic", "id"), &symbols, &nodes, 1, &[])
        .unwrap();
    assert_eq!(
        applied.report().entries()[applied.ordinal()].kind,
        Kind::Theorem
    );
    for (name, expected) in [
        (("poly", "hidden"), Error::Private("poly.hidden".into())),
        (("logic", "axiom"), Error::NotTheorem),
        (("logic", "alias"), Error::NotTheorem),
        (
            ("logic", "missing"),
            Error::UnknownName("logic.missing".into()),
        ),
    ] {
        assert_eq!(
            l.apply_theorem(name, &symbols, &nodes, 1, &[]).unwrap_err(),
            expected
        );
    }
    assert_eq!(
        l.apply_theorem(("logic", "id"), &symbols, &nodes, 1, &[usize::MAX])
            .unwrap_err(),
        Error::Malformed
    );
    assert_eq!(
        l.apply_theorem(
            ("logic", "id"),
            &[("logic", "alias"), ("poly", "hidden")],
            &nodes,
            1,
            &[]
        )
        .unwrap_err(),
        Error::Private("poly.hidden".into())
    );
    assert_eq!(
        l.apply_theorem(("logic", "id"), &[], &[Pi(0, 0)], 0, &[])
            .unwrap_err(),
        Error::Malformed
    );
    assert!(matches!(
        l.apply_theorem(("logic", "id"), &[], &[Var(0)], 0, &[]),
        Err(Error::Kernel(_))
    ));
    assert!(matches!(
        l.apply_theorem(("logic", "id"), &[], &[Sort(0)], 0, &[]),
        Err(Error::Kernel(_))
    ));
}

#[test]
fn checked_application_reserves_generated_nodes_and_declaration() {
    let modules = [polymorphic_identity()];
    let l = link(&modules, &lock(&modules)).unwrap();
    let mut nodes = vec![Sort(0), Var(0), Var(1), Pi(1, 2), Pi(0, 3)];
    nodes.resize(library::MAX_TOTAL_NODES - l.nodes().len() - 1, Sort(0));
    let result = l
        .apply_theorem(("poly", "id"), &[], &nodes, 4, &[])
        .unwrap();
    assert_eq!(result.nodes().len(), library::MAX_TOTAL_NODES);
    assert_eq!(
        l.apply_theorem(("poly", "id"), &[], &nodes, 4, &[0])
            .unwrap_err(),
        Error::Limit
    );
    nodes.push(Sort(0));
    assert_eq!(
        l.apply_theorem(("poly", "id"), &[], &nodes, 4, &[])
            .unwrap_err(),
        Error::Limit
    );
    let mut m = polymorphic_identity();
    m.items.extend(
        (m.items.len()..library::MAX_TOTAL_ITEMS)
            .map(|i| item(&format!("p{i}"), true, Declaration::Postulate { ty: 0 })),
    );
    let modules = [m];
    let full = link(&modules, &lock(&modules)).unwrap();
    assert_eq!(
        full.apply_theorem(("poly", "id"), &[], &nodes[..5], 4, &[])
            .unwrap_err(),
        Error::Limit
    );
}

#[test]
fn bounded_application_search_finds_shortest_spine_and_keeps_assumptions() {
    use library::ApplicationSearchOptions as Options;
    let mut base = logic();
    base.items
        .push(item("h", true, Declaration::Postulate { ty: 1 }));
    base.items
        .push(item("Q", true, Declaration::Postulate { ty: 0 }));
    let modules = [base, polymorphic_identity()];
    let l = link(&modules, &lock(&modules)).unwrap();
    let symbols = [("logic", "P"), ("logic", "h"), ("logic", "Q")];
    let nodes = [Global(0), Global(1), Global(2), Pi(0, 0)];
    let search = |goal, pool: &[usize], max_arguments, max_attempts| {
        l.search_theorem_application(
            ("poly", "id"),
            &symbols,
            &nodes,
            goal,
            pool,
            Options {
                max_arguments,
                max_attempts,
            },
        )
    };
    // The earlier Q and h choices fail; repeated P is deduplicated.
    let result = search(3, &[2, 1, 0, 0], 2, 4).unwrap();
    assert_eq!(result.arguments(), Some(&[0][..]));
    assert_eq!(result.attempts(), 4);
    let result = search(0, &[2, 1, 0], 2, 13).unwrap();
    assert_eq!(result.arguments(), Some(&[0, 1][..]));
    assert_eq!(result.attempts(), 12);
    let proof = result.proof().unwrap();
    assert_eq!(
        proof.report().entries()[proof.ordinal()].assumptions,
        [
            l.lookup("logic", "P").unwrap(),
            l.lookup("logic", "h").unwrap()
        ]
    );
    trust::verify_claim(
        proof.nodes(),
        proof.declarations(),
        proof.report().entries(),
    )
    .unwrap();
    assert_eq!(search(0, &[2, 1, 0], 2, 11).unwrap_err(), Error::Limit);
    let no_match = search(2, &[0, 1], 2, 7).unwrap();
    assert_eq!(no_match.attempts(), 7);
    assert!(no_match.proof().is_none());
    assert!(no_match.arguments().is_none());
    assert_eq!(search(2, &[0, 1], 2, 6).unwrap_err(), Error::Limit);
    let empty = search(0, &[], 4, 1).unwrap();
    assert_eq!(empty.attempts(), 1);
    assert!(empty.proof().is_none());
}

#[test]
fn bounded_application_search_validates_inputs_and_distinguishes_limits() {
    use library::ApplicationSearchOptions as Options;
    let modules = [polymorphic_identity()];
    let l = link(&modules, &lock(&modules)).unwrap();
    let nodes = [Sort(0), Var(0), Var(1), Pi(1, 2), Pi(0, 3)];
    let opt = Options {
        max_arguments: 0,
        max_attempts: 1,
    };
    let search = |symbols: &[(&str, &str)],
                  nodes: &[lojban_proof::dependent::Expr],
                  goal,
                  pool: &[usize],
                  options| {
        l.search_theorem_application(("poly", "id"), symbols, nodes, goal, pool, options)
    };
    let direct = search(&[], &nodes, 4, &[], opt).unwrap();
    assert_eq!(direct.arguments(), Some(&[][..]));
    assert_eq!(direct.attempts(), 1);
    assert_eq!(
        search(&[], &nodes, 4, &[usize::MAX], opt).unwrap_err(),
        Error::Malformed
    );
    assert_eq!(
        search(
            &[],
            &nodes,
            4,
            &[],
            Options {
                max_attempts: 0,
                ..opt
            }
        )
        .unwrap_err(),
        Error::Malformed
    );
    assert_eq!(
        search(
            &[],
            &nodes,
            4,
            &[],
            Options {
                max_attempts: library::MAX_APPLICATION_ATTEMPTS + 1,
                ..opt
            }
        )
        .unwrap_err(),
        Error::Limit
    );
    assert_eq!(
        search(
            &[],
            &nodes,
            4,
            &[],
            Options {
                max_arguments: library::MAX_APPLICATION_ARGUMENTS + 1,
                ..opt
            }
        )
        .unwrap_err(),
        Error::Limit
    );
    assert_eq!(
        search(&[], &nodes, 4, &[0; library::MAX_APPLICATION_POOL + 1], opt).unwrap_err(),
        Error::Limit
    );
    assert_eq!(
        search(&[("poly", "hidden")], &nodes, 4, &[], opt).unwrap_err(),
        Error::Private("poly.hidden".into())
    );
    assert!(matches!(
        search(&[], &[Sort(0)], 0, &[], opt),
        Err(Error::Kernel(_))
    ));
    assert!(matches!(
        search(&[], &[Var(0)], 0, &[], opt),
        Err(Error::Kernel(_))
    ));
    assert_eq!(
        search(&[], &[Pi(0, 0)], 0, &[], opt).unwrap_err(),
        Error::Malformed
    );
}

#[test]
fn bounded_application_search_agrees_with_explicit_small_cartesian_reference() {
    use library::ApplicationSearchOptions as Options;
    let mut base = logic();
    base.items
        .push(item("h", true, Declaration::Postulate { ty: 1 }));
    base.items
        .push(item("Q", true, Declaration::Postulate { ty: 0 }));
    let modules = [base, polymorphic_identity()];
    let l = link(&modules, &lock(&modules)).unwrap();
    let symbols = [("logic", "P"), ("logic", "h"), ("logic", "Q")];
    let nodes = [Global(0), Global(1), Global(2), Pi(0, 0), Pi(2, 2)];
    // A deliberately simple reference materializes only these tiny products.
    for mask in 0..8 {
        let pool: Vec<usize> = (0..3).filter(|i| mask & (1 << i) != 0).collect();
        let mut spines = vec![vec![]];
        for &a in &pool {
            spines.push(vec![a]);
        }
        for &a in &pool {
            for &b in &pool {
                spines.push(vec![a, b]);
            }
        }
        for goal in [0, 2, 3, 4] {
            let expected = spines.iter().position(|spine| {
                l.apply_theorem(("poly", "id"), &symbols, &nodes, goal, spine)
                    .is_ok()
            });
            let actual = l
                .search_theorem_application(
                    ("poly", "id"),
                    &symbols,
                    &nodes,
                    goal,
                    &pool,
                    Options {
                        max_arguments: 2,
                        max_attempts: spines.len(),
                    },
                )
                .unwrap();
            assert_eq!(actual.arguments(), expected.map(|i| spines[i].as_slice()));
            assert_eq!(actual.attempts(), expected.map_or(spines.len(), |i| i + 1));
        }
    }
}

#[test]
fn pruned_application_search_agrees_with_baseline_and_reduces_probes() {
    use library::ApplicationSearchOptions as Options;
    let mut base = logic();
    base.items
        .push(item("h", true, Declaration::Postulate { ty: 1 }));
    base.items
        .push(item("Q", true, Declaration::Postulate { ty: 0 }));
    let modules = [base, polymorphic_identity()];
    let l = link(&modules, &lock(&modules)).unwrap();
    let symbols = [("logic", "P"), ("logic", "h"), ("logic", "Q")];
    let nodes = [Global(0), Global(1), Global(2), Pi(0, 0), Pi(2, 2)];
    let opts = Options {
        max_arguments: 2,
        max_attempts: 128,
    };
    let mut baseline_total = 0;
    let mut pruned_total = 0;
    for mask in 0..8 {
        let pool: Vec<usize> = (0..3).filter(|i| mask & (1 << i) != 0).collect();
        for goal in [0, 2, 3, 4] {
            let baseline = l
                .search_theorem_application(("poly", "id"), &symbols, &nodes, goal, &pool, opts)
                .unwrap();
            let pruned = l
                .search_theorem_application_pruned(
                    ("poly", "id"),
                    &symbols,
                    &nodes,
                    goal,
                    &pool,
                    opts,
                )
                .unwrap();
            assert_eq!(pruned.arguments(), baseline.arguments());
            assert!(pruned.attempts() <= baseline.attempts());
            baseline_total += baseline.attempts();
            pruned_total += pruned.attempts();
            if let (Some(a), Some(b)) = (baseline.proof(), pruned.proof()) {
                assert_eq!(a.nodes(), b.nodes());
                assert_eq!(a.declarations(), b.declarations());
                assert_eq!(a.report().entries(), b.report().entries());
            }
        }
    }
    eprintln!("32 cases: baseline {baseline_total}, pruned {pruned_total}");
    assert!(pruned_total < baseline_total);
    let pool = [2, 1, 0, 0];
    let baseline = l
        .search_theorem_application(("poly", "id"), &symbols, &nodes, 0, &pool, opts)
        .unwrap();
    let pruned = l
        .search_theorem_application_pruned(("poly", "id"), &symbols, &nodes, 0, &pool, opts)
        .unwrap();
    assert_eq!(baseline.attempts(), 12);
    assert_eq!(pruned.attempts(), 9);
    assert_eq!(pruned.arguments(), Some(&[0, 1][..]));
    assert_eq!(
        l.search_theorem_application_pruned(
            ("poly", "id"),
            &symbols,
            &nodes,
            0,
            &pool,
            Options {
                max_attempts: 8,
                ..opts
            }
        )
        .unwrap_err(),
        Error::Limit
    );
    assert!(l
        .search_theorem_application_pruned(
            ("poly", "id"),
            &symbols,
            &nodes,
            0,
            &pool,
            Options {
                max_attempts: 9,
                ..opts
            }
        )
        .unwrap()
        .proof()
        .is_some());
}

#[test]
fn pruned_search_handles_four_arguments_and_hard_attempt_cap() {
    use library::ApplicationSearchOptions as Options;
    let mut base = logic();
    base.items
        .push(item("h", true, Declaration::Postulate { ty: 1 }));
    base.nodes.extend([
        Pi(1, 2),
        Pi(1, 5),
        Pi(1, 6),
        Var(3),
        Lam(1, 8),
        Lam(1, 9),
        Lam(1, 10),
        Lam(1, 11),
    ]);
    base.items.push(item("four", true, def(7, 12)));
    let modules = [base];
    let l = link(&modules, &lock(&modules)).unwrap();
    let symbols = [("logic", "P"), ("logic", "h")];
    let nodes = [Global(0), Global(1)];
    let opts = Options {
        max_arguments: 4,
        max_attempts: 5,
    };
    let result = l
        .search_theorem_application_pruned(("logic", "four"), &symbols, &nodes, 0, &[1], opts)
        .unwrap();
    assert_eq!(result.arguments(), Some(&[1, 1, 1, 1][..]));
    assert_eq!(result.attempts(), 5);
    let proof = result.proof().unwrap();
    assert_eq!(
        proof.report().entries()[proof.ordinal()].assumptions,
        [0, 2]
    );
    assert!(l
        .search_theorem_application_pruned(
            ("logic", "four"),
            &symbols,
            &nodes,
            0,
            &[1],
            Options {
                max_arguments: 3,
                ..opts
            }
        )
        .unwrap()
        .proof()
        .is_none());
    let mut nodes = vec![Global(0)];
    nodes.extend([Global(1); 32]);
    let pool: Vec<_> = (1..=32).collect();
    assert_eq!(
        l.search_theorem_application_pruned(
            ("logic", "four"),
            &symbols,
            &nodes,
            0,
            &pool,
            Options {
                max_attempts: 128,
                ..opts
            }
        )
        .unwrap_err(),
        Error::Limit
    );
}

#[test]
fn pruned_search_checks_goal_references_and_kernel_limits() {
    use library::ApplicationSearchOptions as Options;
    let modules = [polymorphic_identity()];
    let l = link(&modules, &lock(&modules)).unwrap();
    let nodes = [Sort(0), Var(0), Var(1), Pi(1, 2), Pi(0, 3)];
    let opts = Options {
        max_arguments: 1,
        max_attempts: 1,
    };
    let search = |symbols: &[(&str, &str)],
                  nodes: &[lojban_proof::dependent::Expr],
                  root,
                  pool: &[usize],
                  options| {
        l.search_theorem_application_pruned(("poly", "id"), symbols, nodes, root, pool, options)
    };
    assert_eq!(
        search(&[], &nodes, 4, &[], opts).unwrap().arguments(),
        Some(&[][..])
    );
    assert_eq!(
        search(&[], &nodes, 4, &[usize::MAX], opts).unwrap_err(),
        Error::Malformed
    );
    assert_eq!(
        search(
            &[],
            &nodes,
            4,
            &[],
            Options {
                max_attempts: 0,
                ..opts
            }
        )
        .unwrap_err(),
        Error::Malformed
    );
    assert_eq!(
        search(&[], &nodes, 4, &[0; 33], opts).unwrap_err(),
        Error::Limit
    );
    assert_eq!(
        search(&[("poly", "hidden")], &nodes, 4, &[], opts).unwrap_err(),
        Error::Private("poly.hidden".into())
    );
    assert!(matches!(
        search(&[], &[Sort(0)], 0, &[], opts),
        Err(Error::Kernel(_))
    ));
    assert_eq!(
        search(&[], &[Pi(0, 0)], 0, &[], opts).unwrap_err(),
        Error::Malformed
    );
    // Root probe fits the arena; a subsequent candidate would exceed it.
    let mut padded = vec![Sort(0), Var(0), Var(1), Pi(1, 2), Pi(0, 3), Pi(4, 4)];
    padded.resize(library::MAX_TOTAL_NODES - l.nodes().len() - 1, Sort(0));
    assert_eq!(
        search(
            &[],
            &padded,
            5,
            &[4],
            Options {
                max_attempts: 2,
                ..opts
            }
        )
        .unwrap_err(),
        Error::Limit
    );
}
