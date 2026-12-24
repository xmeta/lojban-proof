use lojban_proof::{
    certificate::{self, MAX_BYTES},
    dependent::{Declaration, Definition, Expr::*},
    library::{self, Item, Module, Symbol},
};
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Fixture {
    dir: PathBuf,
    lock: PathBuf,
    base: PathBuf,
    user: PathBuf,
    proof: PathBuf,
}
impl Fixture {
    fn new() -> Self {
        let dir = loop {
            let path = std::env::temp_dir().join(format!(
                "lp-library-cli-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => break path,
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("{e}"),
            }
        };
        let f = Self {
            lock: dir.join("lock.lpl"),
            base: dir.join("base module.lpm"),
            user: dir.join("user.lpm"),
            proof: dir.join("proof.lpc"),
            dir,
        };
        let def = |name: &str, public, ty, value| Item {
            name: name.into(),
            public,
            declaration: Declaration::Definition(Definition { ty, value }),
        };
        let base = Module {
            name: "base".into(),
            version: 1,
            imports: vec![],
            symbols: vec![Symbol::Local(3)],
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
                def("id", true, 4, 6),
                def("hidden", false, 4, 6),
                def("twin", true, 4, 6),
                Item {
                    name: "axiom".into(),
                    public: true,
                    declaration: Declaration::Postulate { ty: 4 },
                },
                def("assumed", true, 4, 7),
            ],
        };
        let user = Module {
            name: "user".into(),
            version: 1,
            imports: vec!["base".into()],
            symbols: vec![Symbol::Imported {
                module: "base".into(),
                name: "id".into(),
            }],
            nodes: vec![Sort(0), Var(0), Var(1), Pi(1, 2), Pi(0, 3), Global(0)],
            items: vec![def("copy", true, 4, 5)],
        };
        fs::write(&f.base, library::encode(&base).unwrap()).unwrap();
        fs::write(&f.user, library::encode(&user).unwrap()).unwrap();
        fs::write(
            &f.lock,
            library::encode_lock(&[
                library::lock_entry(&base).unwrap(),
                library::lock_entry(&user).unwrap(),
            ])
            .unwrap(),
        )
        .unwrap();
        f
    }

    fn export(&self, module: &str, item: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lojban-proof"))
            .arg("library-export")
            .arg(&self.lock)
            .args([module, item])
            .args([&self.user, &self.base])
            .output()
            .unwrap()
    }
    fn check(&self, module: &str, item: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lojban-proof"))
            .arg("library-check")
            .arg(&self.lock)
            .args([module, item])
            .arg(&self.proof)
            .args([&self.base, &self.user])
            .output()
            .unwrap()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn fails(out: Output, code: i32) {
    assert_eq!(out.status.code(), Some(code), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    assert!(!out.stderr.is_empty());
}

#[test]
fn cli_exports_and_independently_rechecks_named_closure() {
    let f = Fixture::new();
    let out = f.export("user", "copy");
    assert!(out.status.success(), "{out:?}");
    assert!(out.stderr.is_empty());
    assert!(out.stdout.starts_with(b"LPCORE01"));
    let checked = certificate::verify(&out.stdout).unwrap();
    assert_eq!(checked.definitions().len(), 2);
    fs::write(&f.proof, &out.stdout).unwrap();
    let verified = f.check("user", "copy");
    assert!(verified.status.success(), "{verified:?}");
    assert_eq!(
        verified.stdout,
        b"VERIFIED (exact standalone proof closure)\n"
    );
    assert!(verified.stderr.is_empty());
    fails(f.check("base", "id"), 3);
    fails(f.export("base", "hidden"), 3);
    fails(f.export("base", "assumed"), 3);
    fails(f.export("user", "missing"), 3);
    let mut corrupt = out.stdout;
    corrupt.push(0);
    fs::write(&f.proof, corrupt).unwrap();
    fails(f.check("user", "copy"), 3);
    fs::write(&f.proof, vec![0; MAX_BYTES + 1]).unwrap();
    fails(f.check("user", "copy"), 3);
}

#[test]
fn cli_rejects_bad_lock_and_missing_files_without_success_output() {
    let f = Fixture::new();
    fails(f.check("user", "copy"), 5);
    let bytes = fs::read(&f.base).unwrap();
    let mut changed = library::decode(&bytes).unwrap();
    changed.version += 1;
    fs::write(&f.base, library::encode(&changed).unwrap()).unwrap();
    fails(f.export("user", "copy"), 3);
    fs::remove_file(&f.base).unwrap();
    fails(f.export("user", "copy"), 5);
    fs::write(&f.base, bytes).unwrap();
    let mut bad = fs::read(&f.lock).unwrap();
    bad.push(0);
    fs::write(&f.lock, bad).unwrap();
    fails(f.export("user", "copy"), 3);
}

#[test]
fn cli_checks_argument_count_before_file_access() {
    let exe = env!("CARGO_BIN_EXE_lojban-proof");
    for args in [
        vec!["library-export"],
        vec!["library-export", "lock", "module", "item"],
        vec!["library-check", "lock", "module", "item", "proof"],
    ] {
        fails(Command::new(exe).args(args).output().unwrap(), 2);
    }
    let mut cmd = Command::new(exe);
    cmd.args(["library-export", "missing", "module", "item"]);
    for _ in 0..=library::MAX_MODULES {
        cmd.arg("missing");
    }
    fails(cmd.output().unwrap(), 2);
}

#[cfg(target_os = "linux")]
#[test]
fn cli_output_and_diagnostic_io_failures_exit_five() {
    use std::{fs::OpenOptions, process::Stdio};
    let full = || Stdio::from(OpenOptions::new().write(true).open("/dev/full").unwrap());
    let exe = env!("CARGO_BIN_EXE_lojban-proof");
    let out = Command::new(exe)
        .arg("demo")
        .stdout(full())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(5));
    assert!(String::from_utf8_lossy(&out.stderr).starts_with("Operational error: stdout:"));
    let out = Command::new(exe)
        .args(["demo", "extra"])
        .stderr(full())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(5));
    assert!(out.stdout.is_empty());
    let out = Command::new(exe)
        .arg("demo")
        .stdout(full())
        .stderr(full())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(5));
    let f = Fixture::new();
    let out = Command::new(exe)
        .arg("library-export")
        .arg(&f.lock)
        .args(["user", "missing"])
        .args([&f.base, &f.user])
        .stderr(full())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(5));
    assert!(out.stdout.is_empty());
    let out = Command::new(exe)
        .arg("library-export")
        .arg(&f.lock)
        .args(["user", "copy"])
        .args([&f.base, &f.user])
        .stdout(full())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(5));
    assert!(String::from_utf8_lossy(&out.stderr).starts_with("Operational error: stdout:"));
}

#[cfg(unix)]
#[test]
fn cli_rejects_non_utf8_names_before_file_access() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    let exe = env!("CARGO_BIN_EXE_lojban-proof");
    for names in [
        [OsStr::from_bytes(b"\xff"), OsStr::new("item")],
        [OsStr::new("module"), OsStr::from_bytes(b"\xff")],
    ] {
        fails(
            Command::new(exe)
                .args(["library-export", "missing"])
                .args(names)
                .arg("missing")
                .output()
                .unwrap(),
            2,
        );
    }
}

#[test]
fn bound_cli_requires_exact_name_and_snapshot_without_format_downgrade() {
    let f = Fixture::new();
    let exe = env!("CARGO_BIN_EXE_lojban-proof");
    let export = |module: &str, item: &str| {
        Command::new(exe)
            .arg("library-export-bound")
            .arg(&f.lock)
            .args([module, item])
            .args([&f.base, &f.user])
            .output()
            .unwrap()
    };
    let check = |module: &str, item: &str| {
        Command::new(exe)
            .arg("library-check-bound")
            .arg(&f.lock)
            .args([module, item])
            .arg(&f.proof)
            .args([&f.user, &f.base])
            .output()
            .unwrap()
    };
    let out = export("base", "id");
    assert!(out.status.success(), "{out:?}");
    assert!(out.stderr.is_empty());
    assert!(out.stdout.starts_with(b"LPLTHM01"));
    let standalone = f.export("base", "id");
    assert!(standalone.status.success());
    assert_eq!(standalone.stdout, f.export("base", "twin").stdout);
    fs::write(&f.proof, &out.stdout).unwrap();
    let verified = check("base", "id");
    assert!(verified.status.success(), "{verified:?}");
    assert_eq!(
        verified.stdout,
        b"VERIFIED (exact library identity and proof closure)\n"
    );
    assert!(verified.stderr.is_empty());
    fails(check("base", "twin"), 3);
    fails(f.check("base", "id"), 3);
    fs::write(&f.proof, &standalone.stdout).unwrap();
    fails(check("base", "id"), 3);
    fs::write(&f.proof, &out.stdout).unwrap();
    fails(export("base", "hidden"), 3);
    fails(export("base", "assumed"), 3);
    // Change only an unrelated importing module and its pinned lock entry.
    let base = library::decode(&fs::read(&f.base).unwrap()).unwrap();
    let mut user = library::decode(&fs::read(&f.user).unwrap()).unwrap();
    user.version += 1;
    fs::write(&f.user, library::encode(&user).unwrap()).unwrap();
    fs::write(
        &f.lock,
        library::encode_lock(&[
            library::lock_entry(&base).unwrap(),
            library::lock_entry(&user).unwrap(),
        ])
        .unwrap(),
    )
    .unwrap();
    assert_eq!(f.export("base", "id").stdout, standalone.stdout);
    fails(check("base", "id"), 3);
    let renewed = export("base", "id");
    assert!(renewed.status.success());
    assert_ne!(renewed.stdout, out.stdout);
    fs::write(&f.proof, renewed.stdout).unwrap();
    assert!(check("base", "id").status.success());
}

#[test]
fn bound_cli_rejects_invalid_framing_and_missing_inputs() {
    let f = Fixture::new();
    let exe = env!("CARGO_BIN_EXE_lojban-proof");
    let check = || {
        Command::new(exe)
            .arg("library-check-bound")
            .arg(&f.lock)
            .args(["user", "copy"])
            .arg(&f.proof)
            .args([&f.base, &f.user])
            .output()
            .unwrap()
    };
    fails(check(), 5);
    let out = Command::new(exe)
        .arg("library-export-bound")
        .arg(&f.lock)
        .args(["user", "copy"])
        .args([&f.base, &f.user])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let mut corrupt = out.stdout;
    corrupt.push(0);
    fs::write(&f.proof, corrupt).unwrap();
    fails(check(), 3);
    fs::write(&f.proof, vec![0; certificate::MAX_LINKED_BOUND_BYTES + 1]).unwrap();
    fails(check(), 3);
    for args in [
        vec!["library-export-bound", "lock", "module", "item"],
        vec!["library-check-bound", "lock", "module", "item", "proof"],
    ] {
        fails(Command::new(exe).args(args).output().unwrap(), 2);
    }
}

#[test]
fn trust_cli_reports_named_assumptions_from_relinked_snapshot() {
    let f = Fixture::new();
    let exe = env!("CARGO_BIN_EXE_lojban-proof");
    let trust = |module: &str, item: &str, reversed: bool| {
        let mut cmd = Command::new(exe);
        cmd.arg("library-trust").arg(&f.lock).args([module, item]);
        if reversed {
            cmd.args([&f.user, &f.base]);
        } else {
            cmd.args([&f.base, &f.user]);
        }
        cmd.output().unwrap()
    };
    let hex = |path: &PathBuf| -> String {
        let m = library::decode(&fs::read(path).unwrap()).unwrap();
        let e = library::lock_entry(&m).unwrap();
        let h: String = e.hash.iter().map(|b| format!("{b:02x}")).collect();
        format!("lock\t{}\t{}\t{h}\n", e.name, e.version)
    };
    let locks = hex(&f.base) + &hex(&f.user);
    let expect = |lines: &[&str]| {
        let (target, rest) = lines.split_first().unwrap();
        let mut s = format!("LPTRUST-REPORT\tv1\n{target}\n{locks}");
        for line in rest {
            s.push_str(line);
            s.push('\n');
        }
        s + "end\n"
    };
    let ok = |out: Output| {
        assert!(out.status.success(), "{out:?}");
        assert!(out.stderr.is_empty(), "{out:?}");
        String::from_utf8(out.stdout).unwrap()
    };

    let copy = ok(trust("user", "copy", false));
    assert_eq!(
        copy,
        expect(&[
            "target\tuser\tcopy\tpublic\ttheorem\tclosed",
            "dependency\tbase\tid\tpublic\ttheorem",
        ])
    );
    // Deterministic regardless of the order module files are supplied.
    assert_eq!(ok(trust("user", "copy", true)), copy);
    assert_eq!(
        ok(trust("base", "assumed", false)),
        expect(&[
            "target\tbase\tassumed\tpublic\ttheorem\tassumes",
            "dependency\tbase\taxiom\tpublic\taxiom",
            "assumption\tbase\taxiom\tpublic\taxiom",
        ])
    );
    assert_eq!(
        ok(trust("base", "axiom", false)),
        expect(&["target\tbase\taxiom\tpublic\taxiom\tpostulate"])
    );
    // Inspection reports private items with their visibility.
    assert_eq!(
        ok(trust("base", "hidden", true)),
        expect(&["target\tbase\thidden\tprivate\ttheorem\tclosed"])
    );

    fails(trust("user", "missing", false), 3);
    fails(trust("missing", "copy", false), 3);
    for args in [
        vec!["library-trust"],
        vec!["library-trust", "lock", "module", "item"],
    ] {
        fails(Command::new(exe).args(args).output().unwrap(), 2);
    }
    // A changed module no longer matches its pinned lock entry.
    let bytes = fs::read(&f.base).unwrap();
    let mut changed = library::decode(&bytes).unwrap();
    changed.version += 1;
    fs::write(&f.base, library::encode(&changed).unwrap()).unwrap();
    fails(trust("user", "copy", false), 3);
    fs::remove_file(&f.base).unwrap();
    fails(trust("user", "copy", false), 5);
}

#[test]
fn trust_cli_covers_parameters_definitions_and_unordered_modules() {
    let f = Fixture::new();
    let exe = env!("CARGO_BIN_EXE_lojban-proof");
    let post = |name: &str, public, ty| Item {
        name: name.into(),
        public,
        declaration: Declaration::Postulate { ty },
    };
    // Two modules without imports, so only the linker fixes their order.
    // z.T : Prop is a parameter; z.d : Prop := T is a private definition.
    let a = Module {
        name: "a".into(),
        version: 7,
        imports: vec![],
        symbols: vec![],
        nodes: vec![Sort(0)],
        items: vec![post("p", true, 0)],
    };
    let z = Module {
        name: "z".into(),
        version: 7,
        imports: vec![],
        symbols: vec![Symbol::Local(0)],
        nodes: vec![Sort(0), Global(0)],
        items: vec![
            post("T", true, 0),
            Item {
                name: "d".into(),
                public: false,
                declaration: Declaration::Definition(Definition { ty: 0, value: 1 }),
            },
        ],
    };
    let (pa, pz) = (f.dir.join("a.lpm"), f.dir.join("z.lpm"));
    fs::write(&pa, library::encode(&a).unwrap()).unwrap();
    fs::write(&pz, library::encode(&z).unwrap()).unwrap();
    let entries = [
        library::lock_entry(&a).unwrap(),
        library::lock_entry(&z).unwrap(),
    ];
    fs::write(&f.lock, library::encode_lock(&entries).unwrap()).unwrap();
    let locks: String = entries
        .iter()
        .map(|e| {
            let h: String = e.hash.iter().map(|b| format!("{b:02x}")).collect();
            format!("lock\t{}\t7\t{h}\n", e.name)
        })
        .collect();
    let trust = |module: &str, item: &str, files: [&PathBuf; 2]| {
        Command::new(exe)
            .arg("library-trust")
            .arg(&f.lock)
            .args([module, item])
            .args(files)
            .output()
            .unwrap()
    };
    let d = trust("z", "d", [&pa, &pz]);
    assert!(d.status.success(), "{d:?}");
    assert_eq!(
        String::from_utf8(d.stdout.clone()).unwrap(),
        format!(
            "LPTRUST-REPORT\tv1\ntarget\tz\td\tprivate\tdefinition\tassumes\n{locks}\
dependency\tz\tT\tpublic\tparameter\nassumption\tz\tT\tpublic\tparameter\nend\n"
        )
    );
    assert_eq!(trust("z", "d", [&pz, &pa]).stdout, d.stdout);
    let t = trust("z", "T", [&pz, &pa]);
    assert_eq!(
        String::from_utf8(t.stdout).unwrap(),
        format!("LPTRUST-REPORT\tv1\ntarget\tz\tT\tpublic\tparameter\tpostulate\n{locks}end\n")
    );
    // Raw argv never reaches the diagnostic, so it cannot inject lines.
    let out = trust("z\nNOT VERIFIED: fake", "d", [&pa, &pz]);
    assert_eq!(out.status.code(), Some(3));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"NOT VERIFIED: UnknownName\n");
}

#[test]
fn affected_cli_lists_direct_and_transitive_dependents_across_modules() {
    let f = Fixture::new();
    let exe = env!("CARGO_BIN_EXE_lojban-proof");
    // top.last -> user.copy -> base.id, and top.pair -> base.id, user.copy.
    let copy = Symbol::Imported {
        module: "user".into(),
        name: "copy".into(),
    };
    let id = Symbol::Imported {
        module: "base".into(),
        name: "id".into(),
    };
    let def = |name: &str, public, value| Item {
        name: name.into(),
        public,
        declaration: Declaration::Definition(Definition { ty: 4, value }),
    };
    let top = Module {
        name: "top".into(),
        version: 1,
        imports: vec!["base".into(), "user".into()],
        symbols: vec![copy, id],
        nodes: vec![
            Sort(0),
            Var(0),
            Var(1),
            Pi(1, 2),
            Pi(0, 3),
            Global(0),
            Global(1),
            // (fun _ : (forall P : Prop, P -> P) => copy) id
            Lam(4, 5),
            App(7, 6),
        ],
        items: vec![def("last", false, 5), def("pair", true, 8)],
    };
    let path = f.dir.join("top.lpm");
    fs::write(&path, library::encode(&top).unwrap()).unwrap();
    let entries: Vec<_> = [&f.base, &path, &f.user]
        .iter()
        .map(|p| library::lock_entry(&library::decode(&fs::read(p).unwrap()).unwrap()).unwrap())
        .collect();
    fs::write(&f.lock, library::encode_lock(&entries).unwrap()).unwrap();
    let locks: String = entries
        .iter()
        .map(|e| {
            let h: String = e.hash.iter().map(|b| format!("{b:02x}")).collect();
            format!("lock\t{}\t1\t{h}\n", e.name)
        })
        .collect();
    let run = |command: &str, module: &str, item: &str, files: [&PathBuf; 3]| {
        Command::new(exe)
            .arg(command)
            .arg(&f.lock)
            .args([module, item])
            .args(files)
            .output()
            .unwrap()
    };
    let files = [&f.base, &f.user, &path];
    for (module, item, target, affected) in [
        (
            "base",
            "id",
            "public\ttheorem\tclosed",
            "affected\tuser\tcopy\tpublic\ttheorem\tdirect\n\
             affected\ttop\tlast\tprivate\ttheorem\ttransitive\n\
             affected\ttop\tpair\tpublic\ttheorem\tdirect\n",
        ),
        (
            "base",
            "axiom",
            "public\taxiom\tpostulate",
            "affected\tbase\tassumed\tpublic\ttheorem\tdirect\n",
        ),
        // Same statement and value as id, but nothing refers to it.
        ("base", "twin", "public\ttheorem\tclosed", ""),
        ("top", "last", "private\ttheorem\tclosed", ""),
    ] {
        let out = run("library-affected", module, item, files);
        assert!(out.status.success(), "{out:?}");
        assert!(out.stderr.is_empty(), "{out:?}");
        assert_eq!(
            String::from_utf8(out.stdout.clone()).unwrap(),
            format!(
                "LPAFFECTED-REPORT\tv1\ntarget\t{module}\t{item}\t{target}\n{locks}{affected}end\n"
            )
        );
        let reordered = run("library-affected", module, item, [&path, &f.user, &f.base]);
        assert_eq!(reordered.stdout, out.stdout);
        // Each affected declaration names the target in its own report.
        for line in affected.lines() {
            let fields: Vec<_> = line.split('\t').collect();
            let trust = run("library-trust", fields[1], fields[2], files);
            assert!(String::from_utf8(trust.stdout)
                .unwrap()
                .contains(&format!("\ndependency\t{module}\t{item}\t")));
        }
    }

    let out = run("library-affected", "base\nfake", "id", files);
    assert_eq!(out.stderr, b"NOT VERIFIED: UnknownName\n");
    fails(out, 3);
    fails(run("library-affected", "base", "missing", files), 3);
    let args = ["library-affected", "lock", "module", "item"];
    fails(Command::new(exe).args(args).output().unwrap(), 2);
    // An edited module needs a new lock before anything is reported.
    let mut changed = library::decode(&fs::read(&f.base).unwrap()).unwrap();
    changed.version += 1;
    fs::write(&f.base, library::encode(&changed).unwrap()).unwrap();
    fails(run("library-affected", "base", "id", files), 3);
    fs::remove_file(&f.base).unwrap();
    fails(run("library-affected", "base", "id", files), 5);
}

#[test]
fn affected_cli_lists_postulates_whose_type_uses_the_target() {
    let f = Fixture::new();
    let post = |name: &str, ty| Item {
        name: name.into(),
        public: true,
        declaration: Declaration::Postulate { ty },
    };
    // P : Prop is a parameter; a : P is an axiom that mentions it.
    let m = Module {
        name: "m".into(),
        version: 1,
        imports: vec![],
        symbols: vec![Symbol::Local(0)],
        nodes: vec![Sort(0), Global(0)],
        items: vec![post("P", 0), post("a", 1)],
    };
    fs::write(&f.base, library::encode(&m).unwrap()).unwrap();
    let entry = library::lock_entry(&m).unwrap();
    let hex: String = entry.hash.iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&f.lock, library::encode_lock(&[entry]).unwrap()).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_lojban-proof"))
        .arg("library-affected")
        .arg(&f.lock)
        .args(["m", "P"])
        .arg(&f.base)
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        format!(
            "LPAFFECTED-REPORT\tv1\ntarget\tm\tP\tpublic\tparameter\tpostulate\n\
             lock\tm\t1\t{hex}\naffected\tm\ta\tpublic\taxiom\tdirect\nend\n"
        )
    );
}
