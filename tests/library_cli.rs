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
            items: vec![def("id", true, 4, 6), def("hidden", false, 4, 6)],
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
