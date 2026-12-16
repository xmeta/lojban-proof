use lojban_proof::dependent::{Declaration, Expr::Sort};
use lojban_proof::library::{link, lock_entry, Linked, Module};

fn module(name: &str, imports: &[&str]) -> Module {
    Module {
        name: name.into(),
        version: 1,
        imports: imports.iter().map(|s| s.to_string()).collect(),
        symbols: vec![],
        nodes: vec![],
        items: vec![],
    }
}

fn snapshot(modules: &[Module]) -> Linked {
    let mut lock: Vec<_> = modules.iter().map(|m| lock_entry(m).unwrap()).collect();
    lock.sort_by(|a, b| a.name.cmp(&b.name));
    link(modules, &lock).unwrap()
}

#[test]
fn diamond_version_change_and_unrelated_modules() {
    let old = vec![
        module("root", &[]),
        module("left", &["root"]),
        module("right", &["root"]),
        module("top", &["left", "right"]),
        module("unrelated", &[]),
    ];
    let mut new = old.clone();
    new[0].version += 1;
    new.reverse();
    let a = snapshot(&old);
    let b = snapshot(&new);
    let impact = a.change_impact(&b);
    assert_eq!(impact.changed, ["root"]);
    assert!(impact.added.is_empty() && impact.removed.is_empty());
    assert_eq!(impact.invalidate, ["root", "left", "right", "top"]);
    assert_eq!(impact.recheck, impact.invalidate);
    assert_eq!(impact.old_lock, a.lock());
    assert_eq!(impact.new_lock, b.lock());
}

#[test]
fn same_version_content_change_and_ordinal_shift() {
    let mut base = module("base", &[]);
    base.nodes.push(Sort(0));
    base.items.push(lojban_proof::library::Item {
        name: "P".into(),
        public: true,
        declaration: Declaration::Postulate { ty: 0 },
    });
    let old = snapshot(&[base.clone(), module("user", &["base"])]);
    base.items[0].public = false;
    let mut added = module("aaa", &[]);
    added.nodes.push(Sort(0));
    added.items.push(base.items[0].clone());
    let new = snapshot(&[module("user", &["base"]), added, base]);
    let impact = old.change_impact(&new);
    assert_eq!(impact.changed, ["base"]);
    assert_eq!(impact.added, ["aaa"]);
    assert!(impact.removed.is_empty());
    assert_eq!(impact.invalidate, ["base", "user"]);
    assert_eq!(impact.recheck, ["aaa", "base", "user"]);
    assert_ne!(old.lookup("base", "P"), new.lookup("base", "P"));
}

#[test]
fn removed_and_added_imports_use_their_own_graphs() {
    let old = snapshot(&[
        module("old", &[]),
        module("middle", &["old"]),
        module("leaf", &["middle"]),
        module("stable", &[]),
    ]);
    let new = snapshot(&[
        module("new", &[]),
        module("middle", &["new"]),
        module("leaf", &["middle"]),
        module("stable", &[]),
    ]);
    let impact = old.change_impact(&new);
    assert_eq!(impact.added, ["new"]);
    assert_eq!(impact.removed, ["old"]);
    assert_eq!(impact.changed, ["middle"]);
    assert_eq!(impact.invalidate, ["old", "middle", "leaf"]);
    assert_eq!(impact.recheck, ["new", "middle", "leaf"]);
    let reverse = new.change_impact(&old);
    assert_eq!(reverse.invalidate, impact.recheck);
    assert_eq!(reverse.recheck, impact.invalidate);
    assert_eq!(reverse.added, impact.removed);
    assert_eq!(reverse.removed, impact.added);
}

#[test]
fn unchanged_and_empty_snapshots() {
    let a = snapshot(&[module("b", &["a"]), module("a", &[])]);
    let b = snapshot(&[module("a", &[]), module("b", &["a"])]);
    let same = a.change_impact(&b);
    assert!(same.added.is_empty());
    assert!(same.removed.is_empty());
    assert!(same.changed.is_empty());
    assert!(same.invalidate.is_empty());
    assert!(same.recheck.is_empty());
    let empty = snapshot(&[]);
    let add = empty.change_impact(&a);
    assert_eq!(add.added, ["a", "b"]);
    assert_eq!(add.recheck, ["a", "b"]);
    assert!(add.invalidate.is_empty());
    let remove = a.change_impact(&empty);
    assert_eq!(remove.removed, ["a", "b"]);
    assert_eq!(remove.invalidate, ["a", "b"]);
    assert!(remove.recheck.is_empty());
    assert!(empty.change_impact(&empty).recheck.is_empty());
}

#[test]
fn impact_matches_reference_reachability_for_many_dags() {
    // Exhaust all 64 possible forward-import DAGs of four modules and
    // each possible nonempty subset of directly changed modules.
    let names = ["a", "b", "c", "d"];
    for edges in 0u32..64 {
        let mut bit = 0;
        let mut modules = Vec::new();
        for (i, name) in names.iter().enumerate() {
            let mut imports = Vec::new();
            for dependency in &names[..i] {
                if edges & (1 << bit) != 0 {
                    imports.push(*dependency);
                }
                bit += 1;
            }
            modules.push(module(name, &imports));
        }
        let old = snapshot(&modules);
        for mask in 1u32..16 {
            let mut revised = modules.clone();
            let mut expected = std::collections::BTreeSet::new();
            for (i, m) in revised.iter_mut().enumerate() {
                if mask & (1 << i) != 0 {
                    m.version += 1;
                    expected.insert(m.name.clone());
                    expected.extend(old.dependents(&m.name));
                }
            }
            let new = snapshot(&revised);
            let impact = old.change_impact(&new);
            let ordered: Vec<_> = old
                .order()
                .iter()
                .filter(|m| expected.contains(*m))
                .cloned()
                .collect();
            assert_eq!(impact.invalidate, ordered, "edges={edges} mask={mask}");
            assert_eq!(impact.recheck, ordered, "edges={edges} mask={mask}");
        }
    }
}
