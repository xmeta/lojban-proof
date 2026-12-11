use std::process::Command;

#[test]
fn demo_and_invalid_arguments() {
    let exe = env!("CARGO_BIN_EXE_lojban-proof");
    let out = Command::new(exe).arg("demo").output().unwrap();
    assert!(out.status.success());
    assert_eq!(out.stdout, b"VERIFIED (experimental core): P -> P\n");
    for args in [vec![], vec!["wrong"], vec!["demo", "extra"]] {
        let out = Command::new(exe).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
}

#[cfg(unix)]
#[test]
fn non_utf8_argument() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    let out = Command::new(env!("CARGO_BIN_EXE_lojban-proof"))
        .arg(OsStr::from_bytes(b"\xff"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).starts_with("Usage:"));
}
