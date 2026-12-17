use crate::{ast::Kind, elab::elaborate, ir::*, proof::*};
use lojban_peg_rs::LojbanParser;
use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
    sync::Arc,
};

fn temporary_environment(bytes: &[u8]) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!(
        "lojban-proof-flp1-{}-{}.tsv",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&path, bytes).unwrap();
    path
}

fn invoke_cli(path: &Path, source: &str) -> std::result::Result<(), crate::RunError> {
    crate::run(vec![
        OsString::from("verify"),
        path.as_os_str().to_owned(),
        OsString::from("0"),
        OsString::from(source),
    ])
}

fn env() -> Environment {
    Environment::from_tsv("ko'a\t-\tA\nko'e\t-\tA\nko'i\t-\tB\nblanu\t-\tA\nxunre\t-\tA\npelxu\t-\tA\nprami\t-\tA,B\nbu'a\t-\tA\nbu'e\t-\tA,B\nbu'i\t-\tA\nbu'a\t1\tA\nbu'a\t2\tA\nbu'a\t3\tA\nda\t-\tA\nde\t-\tA\ndi\t-\tB\nda\t1\tA\n").unwrap()
}
fn parse(s: &str) -> Document {
    elaborate(&mut LojbanParser::new(), s, &env()).unwrap_or_else(|e| panic!("{s}: {e:?}"))
}
fn reject(s: &str, k: Kind) {
    let e = elaborate(&mut LojbanParser::new(), s, &env()).expect_err(s);
    assert_eq!(e.kind, k, "{s}: {e:?}");
}
fn same(a: &Document, i: usize, b: &Document, j: usize) -> bool {
    alpha_equal(&a.statements[i].formula, &b.statements[j].formula).unwrap()
}

#[test]
fn bound_certificate_binds_environment_source_selection_and_goal() {
    let raw = "ko'a\t-\tA\nko'e\t-\tA\nblanu\t-\tA\n";
    let src = "lo du'u ko'a cu blanu kei cu nibli lo du'u ko'a cu blanu kei .i lo du'u ko'e cu blanu kei cu nibli lo du'u ko'e cu blanu kei";
    let env = Environment::from_tsv(raw).unwrap();
    let doc = elaborate(&mut LojbanParser::new(), src, &env).unwrap();
    let a = bound_certificate(&doc, 0, src, raw).unwrap();
    let b = bound_certificate(&doc, 1, src, raw).unwrap();
    assert_eq!(verify_bound(&doc, 0, src, raw, &a), Ok(()));
    assert_eq!(verify_bound(&doc, 1, src, raw, &b), Ok(()));
    assert_eq!(bound_certificate(&doc, 0, src, raw).unwrap(), a);
    assert_eq!(verify_bound(&doc, 1, src, raw, &a), Err(Verdict::Rejected));
    // Altering the header does not turn a proof of one proposition
    // into a proof of the other.
    let mut forged = a.clone();
    forged[20..24].copy_from_slice(&1u32.to_le_bytes());
    assert_eq!(
        verify_bound(&doc, 1, src, raw, &forged),
        Err(Verdict::Rejected)
    );
    for n in 0..a.len() {
        assert!(verify_bound(&doc, 0, src, raw, &a[..n]).is_err());
    }
    let mut extra = a.clone();
    extra.push(0);
    assert!(verify_bound(&doc, 0, src, raw, &extra).is_err());
    let mut wrong_version = a.clone();
    wrong_version[7] = b'2';
    assert_eq!(
        verify_bound(&doc, 0, src, raw, &wrong_version),
        Err(Verdict::Rejected)
    );
    let mut oversized = a.clone();
    oversized[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(
        verify_bound(&doc, 0, src, raw, &oversized),
        Err(Verdict::Limit)
    );
    let swapped = raw.replace("A", "B");
    let other = elaborate(
        &mut LojbanParser::new(),
        src,
        &Environment::from_tsv(&swapped).unwrap(),
    )
    .unwrap();
    assert_eq!(
        verify_bound(&other, 0, src, &swapped, &a),
        Err(Verdict::Rejected)
    );
    let mut forged = a.clone();
    forged[24..24 + raw.len()].copy_from_slice(swapped.as_bytes());
    // A and B can lower to isomorphic closed types, so the actual
    // externally supplied environment bytes are the identity boundary.
    // A self-consistent rewrite is not an authenticated original artifact.
    assert_eq!(verify_bound(&other, 0, src, &swapped, &forged), Ok(()));
    assert_eq!(
        verify_bound(&doc, 0, src, raw, &forged),
        Err(Verdict::Rejected)
    );
    let changed = src.replace("ko'a", "ko'e");
    let changed_doc = elaborate(&mut LojbanParser::new(), &changed, &env).unwrap();
    assert_eq!(
        verify_bound(&changed_doc, 0, &changed, raw, &a),
        Err(Verdict::Rejected)
    );
}

#[test]
fn typed_unary_binary_and_alias() {
    let d = parse("ko'a cu blanu cei broda xi pa .i broda xipa .i ko'e cu broda xi pa");
    assert!(same(&d, 0, &d, 1));
    assert!(!same(&d, 0, &d, 2));
    assert_eq!(d.statements[1].dependencies[0].ordinal, 0);
    let d = parse("ko'a cu prami cei broda xi pa ko'i .i ko'e cu broda xi pa");
    assert!(same(&d, 1, &parse("ko'e cu prami ko'i"), 0));
    reject("ko'i cu blanu", Kind::Type);
    reject("ko'a cu prami", Kind::Type);
    reject("broda", Kind::Unbound);
    reject("ko'a cu blanu cei broda .i broda xi no", Kind::Unbound);
    reject(
        "ko'a cu blanu cei broda xi pa .i ko'e cu xunre cei broda xi no pa",
        Kind::Duplicate,
    );
    reject(
        "ko'a cu blanu cei broda xi pa .i brode xi pa",
        Kind::Unbound,
    );
}
#[test]
fn cei_whole_bridi_and_place_overrides() {
    // CLL 7.5 examples 5.5/5.6, 7.6 and 9.2: a resolved antecedent
    // includes its sumti; a following term after a bare selbri fills x2.
    let types =
        Environment::from_tsv("ko'a\t-\tA\nko'e\t-\tA\nko'i\t-\tB\nko'o\t-\tB\nprami\t-\tA,B\n")
            .unwrap();
    let parse = |s: &str| {
        elaborate(&mut LojbanParser::new(), s, &types).unwrap_or_else(|e| panic!("{s}: {e:?}"))
    };
    let source = "ko'a cu prami cei broda ko'i";
    for (suffix, expected) in [
        ("broda", "ko'a cu prami ko'i"),
        ("ko'e cu broda", "ko'e cu prami ko'i"),
        ("broda ko'o", "ko'a cu prami ko'o"),
        ("ko'e cu broda ko'o", "ko'e cu prami ko'o"),
        ("broda cei brode .i brode", "ko'a cu prami ko'i"),
        ("go'i cei brode .i brode", "ko'a cu prami ko'i"),
        (
            "ko'e cu broda cei brode ko'o .i brode",
            "ko'e cu prami ko'o",
        ),
    ] {
        let d = parse(&format!("{source} .i {suffix}"));
        assert!(
            same(&d, d.statements.len() - 1, &parse(expected), 0),
            "{suffix}"
        );
    }
    let d = parse(&format!(
        "{source} .i lo du'u broda ko'o kei cu nibli lo du'u ko'a cu prami ko'o kei"
    ));
    assert_eq!(rust_check(&d, 1), Verdict::Verified);
    for invalid in [
        "ko'a cu prami cei broda",
        "ko'a cu na prami cei broda ko'i",
        "ko'a pu prami cei broda ko'i",
        "ko'a cu prami cei broda ko'i .i broda ra'o",
        "ko'a cu prami cei broda ko'i .i broda ko'e",
        "ko'a cu prami cei broda ko'i .i fe ko'o cu broda",
    ] {
        assert!(
            elaborate(&mut LojbanParser::new(), invalid, &types).is_err(),
            "accepted unsupported CEI input: {invalid}"
        );
    }
}

#[test]
fn hundred_distinct_aliases() {
    fn digits(n: usize) -> String {
        n.to_string()
            .bytes()
            .map(|d| {
                ["no", "pa", "re", "ci", "vo", "mu", "xa", "ze", "bi", "so"][(d - b'0') as usize]
            })
            .collect::<Vec<_>>()
            .join(" ")
    }
    let mut input = (0..100)
        .map(|n| format!("ko'a cu blanu cei broda xi {}", digits(n)))
        .collect::<Vec<_>>();
    input.extend((0..100).map(|n| format!("broda xi {}", digits(n))));
    let d = parse(&input.join(" .i "));
    assert_eq!(d.statements.len(), 200);
    for i in 0..100 {
        assert_eq!(d.statements[100 + i].dependencies[0].ordinal, i);
        assert!(same(&d, i, &d, 100 + i));
    }
}
#[test]
fn quantifiers_and_shared_kernel() {
    let d = parse("ro bu'a ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'a kei");
    assert_eq!(rust_check(&d, 0), Verdict::Verified);
    let d2 = parse("ro bu'i ro de zo'u lo du'u de cu bu'i kei cu nibli lo du'u de cu bu'i kei");
    assert!(same(&d, 0, &d2, 0));
    let d3 = parse(
        "ro bu'e ro da ro di zo'u lo du'u da cu bu'e di kei cu nibli lo du'u da cu bu'e di kei",
    );
    assert_eq!(rust_check(&d3, 0), Verdict::Verified);
    let six=parse("ro bu'a ro bu'e ro bu'i ro bu'a xi pa boi ro bu'a xi re boi ro bu'a xi ci boi ro da zo'u lo du'u da cu bu'a xi ci kei cu nibli lo du'u da cu bu'a xi ci kei");
    assert_eq!(rust_check(&six, 0), Verdict::Verified);
    let ex = parse("su'o bu'a ro da zo'u da cu bu'a");
    assert_eq!(rust_check(&ex, 0), Verdict::Unsupported);
    assert!(render(&ex.statements[0].formula)
        .unwrap()
        .contains("Exists"));
    let neg = parse("ro bu'a ro da zo'u da cu bu'a");
    assert_eq!(rust_check(&neg, 0), Verdict::NotFound);
    reject("da cu bu'a", Kind::Unbound);
    reject("ro bu'a ro da ro da zo'u da cu bu'a", Kind::Duplicate);
    reject("ro bu'a ro di zo'u di cu bu'a", Kind::Type);
    reject(
        "ro bu'a xi pa ro da zo'u da cu bu'a xi pa",
        Kind::UnsupportedReference,
    );
    reject("ro bu'a ro da zo'u da cu bu'a .i da cu bu'a", Kind::Unbound);
}

#[test]
fn certificate_from_real_lojban_and_reparse() {
    let source = "ro bu'a ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'a kei";
    let doc = parse(source);
    let bytes = certificate(&doc, 0).unwrap();
    let verified = lojban_proof::certificate::verify(&bytes).unwrap();
    assert_eq!(verified.dependencies()[0].sort, 0);
    assert!(verified.dependencies()[0].direct.is_empty());
    assert_eq!(bytes, certificate(&parse(source), 0).unwrap());
    let changed = parse(
        "ro bu'e ro da ro di zo'u lo du'u da cu bu'e di kei cu nibli lo du'u da cu bu'e di kei",
    );
    assert_ne!(bytes, certificate(&changed, 0).unwrap());
    assert_eq!(
        certificate(&parse("su'o bu'a ro da zo'u da cu bu'a"), 0),
        Err(Verdict::Unsupported)
    );
    assert_eq!(
        certificate(&parse("ro bu'a ro da zo'u da cu bu'a"), 0),
        Err(Verdict::NotFound)
    );
    assert_eq!(certificate(&doc, 1), Err(Verdict::Rejected));
}
#[test]
fn references_and_revision() {
    let d = parse("ko'a cu blanu .i ko'e cu xunre .i go'e .i go'i xi re");
    assert!(same(&d, 0, &d, 2));
    assert!(same(&d, 1, &d, 3));
    let equivalent = parse("ko'a cu blanu .i ko'e cu xunre .i go'i xi re");
    assert!(same(&d, 2, &equivalent, 2));
    let nested = parse("ko'a cu blanu .i lo du'u go'i kei cu nibli lo du'u go'i kei");
    assert_eq!(rust_check(&nested, 1), Verdict::Verified);
    for s in [
        "go'a",
        "ko'a cu blanu .i go'a",
        "ko'a cu blanu .i ko'e cu xunre .i go'a",
        "nei",
        "no'a",
    ] {
        reject(s, Kind::UnsupportedReference);
    }
    reject("go'i", Kind::Unbound);
    reject("ko'a cu blanu .i go'i xi no", Kind::Unbound);
    reject("ko'a cu blanu .i go'e", Kind::Unbound);
    reject("ro da zo'u da cu blanu .i go'i", Kind::UnsupportedReference);
    let old = parse("ko'a cu blanu .i go'i");
    let new = parse("ko'a cu xunre .i go'i");
    assert_ne!(old.statements[1].id, new.statements[1].id);
    assert!(!same(&old, 1, &new, 1));
    let undo = parse("ko'a cu blanu .i go'i");
    assert_eq!(old.statements[1].id, undo.statements[1].id);
}
#[test]
fn name_boundaries() {
    let a = Name::new("broda", Some("0001"), 0..1).unwrap();
    assert_eq!(a, Name::new("broda", Some("1"), 0..1).unwrap());
    assert_ne!(
        Name::new("broda", None, 0..1).unwrap(),
        Name::new("broda", Some("0"), 0..1).unwrap()
    );
    assert!(Name::new("broda", Some(&"9".repeat(64)), 0..1).is_ok());
    assert_eq!(
        Name::new("broda", Some(&"9".repeat(65)), 0..1)
            .unwrap_err()
            .kind,
        Kind::Limit
    );
    assert!(Environment::from_tsv("bu'a\t1\tA\nbu'a\t01\tB\n").is_err());
    reject("ko'a cu blanu cei broda xi by", Kind::UnsupportedReference);
}

#[test]
fn shadowing_and_capture() {
    let a = parse(
        "ro da zo'u lo du'u ro da zo'u da cu blanu kei cu nibli lo du'u ro de zo'u de cu blanu kei",
    );
    assert_eq!(rust_check(&a, 0), Verdict::Verified);
    let b = parse(
        "ro da zo'u lo du'u ro de zo'u da cu blanu kei cu nibli lo du'u ro de zo'u de cu blanu kei",
    );
    assert!(!same(&a, 0, &b, 0));
    assert_eq!(rust_check(&b, 0), Verdict::NotFound);
    let c = parse("ro da ro bu'a zo'u da cu bu'a");
    let d = parse("ro bu'a ro da zo'u da cu bu'a");
    assert!(!same(&c, 0, &d, 0));
    let indexed = parse("ro da xi pa boi ro bu'a xi re boi zo'u lo du'u da xi pa cu bu'a xi re kei cu nibli lo du'u da xi pa cu bu'a xi re kei");
    assert_eq!(rust_check(&indexed, 0), Verdict::Verified);
}

#[test]
fn rejected_semantics_and_boundaries() {
    for s in [
        "broda xi pa cei broda xi pa",
        "broda xi pa .i ko'a cu blanu cei broda xi pa",
        "ko'a na blanu .i go'i",
        "ko'a pu blanu .i go'i",
        "ko'a cu blanu .i go'i ra'o",
        "lo du'u nei kei cu nibli lo du'u no'a kei",
        "ko'a cu blanu .i go'u",
        "ko'a cu blanu .i go'o",
        "ko'a cu blanu .i zo broda",
        "ko'a cu blanu\naxiom injected : False",
        "ko'a cu blanu cei broda xi vei pa ve'o",
        "bu'a zo'u bu'a",
    ] {
        assert!(
            elaborate(&mut LojbanParser::new(), s, &env()).is_err(),
            "{s}"
        );
    }
    let d = parse("ko'a cu prami ko'i .i ko'e cu go'i");
    assert!(same(&d, 1, &parse("ko'e cu prami ko'i"), 0));
    let d = parse("ko'a cu blanu cei broda xi pa no .i broda xi pano");
    assert!(same(&d, 0, &d, 1));
    let big = "so".repeat(64);
    let d = parse(&format!(
        "ko'a cu blanu cei broda xi {big} .i broda xi {big}"
    ));
    assert!(same(&d, 0, &d, 1));
    reject(
        &format!("ko'a cu blanu cei broda xi {}", "so".repeat(65)),
        Kind::Limit,
    );
    reject(&"a".repeat(crate::ast::MAX_BYTES + 1), Kind::Limit);
}

#[test]
fn cli_distinguishes_invalid_input_from_environment_io_failure() {
    let invalid_utf8 = temporary_environment(&[0xff]);
    let error = invoke_cli(&invalid_utf8, "ko'a cu blanu").unwrap_err();
    assert!(matches!(error, crate::RunError::Input(_)));
    assert_eq!(error.exit_code(), 3);
    fs::remove_file(invalid_utf8).unwrap();

    let valid = temporary_environment(b"ko'a\t-\tA\nblanu\t-\tA\n");
    let error = invoke_cli(&valid, "not a supported Lojban sentence").unwrap_err();
    assert!(matches!(error, crate::RunError::Input(_)));
    assert_eq!(error.exit_code(), 3);
    fs::remove_file(valid).unwrap();

    let missing = std::env::temp_dir().join(format!(
        "lojban-proof-flp1-missing-{}-{}.tsv",
        std::process::id(),
        1
    ));
    let error = invoke_cli(&missing, "ko'a cu blanu").unwrap_err();
    assert!(matches!(error, crate::RunError::Operational(_)));
    assert_eq!(error.exit_code(), 5);
}

#[test]
fn lean_candidate_generation_errors_are_operational() {
    let atom = Arc::new(Formula::Atom(Atom {
        predicate: Symbol::Param(0),
        arguments: vec![],
    }));
    let mut formula = atom.clone();
    for _ in 0..crate::ir::MAX_DEPTH {
        formula = Arc::new(Formula::Arrow(formula, atom.clone()));
    }
    let revision = Arc::new(Revision {
        source: String::new(),
        environment: Environment::default(),
    });
    let doc = Document {
        revision: revision.clone(),
        statements: vec![Statement {
            id: StatementId {
                revision,
                ordinal: 0,
            },
            span: 0..0,
            formula,
            dependencies: vec![],
            references: vec![],
        }],
    };
    let error = crate::generate_candidate(&doc, 0).unwrap_err();
    assert!(matches!(error, crate::RunError::Operational(_)));
    assert_eq!(error.exit_code(), 5);
}

#[test]
fn goal_trace_requires_a_proposition_but_no_proof() {
    let d = parse("ko'a cu blanu .i go'i");
    let first = goal_trace(&d, 0).unwrap();
    let second = goal_trace(&d, 1).unwrap();
    assert!(second.contains("reference\t"));
    let nodes = |s: &str| {
        s.lines()
            .filter(|line| line.starts_with("node\t"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert_eq!(nodes(&first), nodes(&second));
    assert!(first.contains("\tApp\t"));
    assert_eq!(goal_trace(&d, 2), Err(Verdict::Rejected));
    let q = parse("ro bu'a ro da zo'u da cu bu'a");
    assert!(goal_trace(&q, 0).unwrap().contains("\tPi\t"));
    assert_ne!(rust_check(&q, 0), Verdict::Verified);
    let ex = parse("su'o bu'a ro da zo'u da cu bu'a");
    assert_eq!(goal_trace(&ex, 0), Err(Verdict::Unsupported));
}

#[test]
fn equality_is_homogeneous_and_explicit() {
    let d = parse("ro da zo'u da cu du da");
    assert_eq!(
        render(&d.statements[0].formula).unwrap(),
        "(∀ (b0 : A), (b0 = b0))"
    );
    assert_eq!(rust_check(&d, 0), Verdict::Verified);
    let trace = goal_trace(&d, 0).unwrap();
    assert!(trace.starts_with("FLP-1/v2\t"));
    assert!(trace.contains("\tEq\t"));
    let core = certificate(&d, 0).unwrap();
    assert!(core.starts_with(b"LPCORE02"));
    lojban_proof::certificate::verify_v2(&core).unwrap();
    assert!(lojban_proof::certificate::verify(&core).is_err());
    assert!(lean_candidate(&d, 0).unwrap().contains("first | rfl"));
    let other = parse("ro de zo'u de cu du de");
    assert!(same(&d, 0, &other, 0));
    let distinct = parse("ro da ro de zo'u da cu du de");
    let swapped = parse("ro da ro de zo'u de cu du da");
    assert!(!same(&distinct, 0, &swapped, 0));
    assert_eq!(rust_check(&distinct, 0), Verdict::NotFound);
    reject("ko'a cu du ko'i", Kind::Type);
    reject("ro da ro di zo'u da cu du di", Kind::Type);
    reject("ko'a du ko'e", Kind::Unsupported);
    reject("ko'a cu du", Kind::Unsupported);
    reject("ko'a cu du cei broda ko'e", Kind::Unsupported);
    reject("ko'a cu du xi pa ko'e", Kind::UnsupportedReference);
    reject("da cu du da", Kind::Unbound);
    assert!(Environment::from_tsv("du\t-\tA,A\n").is_err());
}

#[test]
fn equality_references_and_artifacts_fail_closed() {
    let source = "ko'a cu du ko'a .i go'i";
    let raw = "ko'a\t-\tA\n";
    let env = Environment::from_tsv(raw).unwrap();
    let d = elaborate(&mut LojbanParser::new(), source, &env).unwrap();
    assert!(same(&d, 0, &d, 1));
    assert_eq!(d.statements[1].references.len(), 1);
    assert_eq!(rust_check(&d, 1), Verdict::Verified);
    let bytes = bound_certificate(&d, 1, source, raw).unwrap();
    assert!(bytes.starts_with(b"LPFLP102"));
    assert_eq!(verify_bound(&d, 1, source, raw, &bytes), Ok(()));
    assert_eq!(
        verify_bound(&d, 0, source, raw, &bytes),
        Err(Verdict::Rejected)
    );
    assert_eq!(
        countermodel(&d, 1, source, raw, Hypotheses::None),
        Err(Verdict::UnsupportedEquality)
    );
    reject("ko'a cu du ko'e .i ko'a cu go'i", Kind::Type);
    let source = "ko'a cu du ko'a .i lo du'u ko'a cu blanu kei cu nibli lo du'u ko'a cu blanu kei";
    let raw = "ko'a\t-\tA\nblanu\t-\tA\n";
    let env = Environment::from_tsv(raw).unwrap();
    let d = elaborate(&mut LojbanParser::new(), source, &env).unwrap();
    assert_eq!(rust_check(&d, 1), Verdict::Verified);
    assert_eq!(
        countermodel(&d, 1, source, raw, Hypotheses::Earlier),
        Err(Verdict::UnsupportedEquality)
    );
}

#[test]
fn equality_hypothesis_is_not_implicit_and_old_artifacts_cannot_prove_it() {
    let src = "ko'a cu du ko'e .i go'i .i lo du'u ko'a cu du ko'e kei cu nibli lo du'u ko'a cu du ko'e kei";
    let doc = parse(src);
    assert_eq!(rust_check(&doc, 0), Verdict::NotFound);
    assert_eq!(rust_check(&doc, 1), Verdict::NotFound);
    assert_eq!(rust_check(&doc, 2), Verdict::Verified);
    reject(
        "ko'a cu du ko'e .i go'i cei broda",
        Kind::UnsupportedReference,
    );
    let raw = "ko'a\t-\tA\nko'e\t-\tA\nblanu\t-\tA\n";
    let env = Environment::from_tsv(raw).unwrap();
    let old = "lo du'u ko'a cu blanu kei cu nibli lo du'u ko'a cu blanu kei";
    let new = "ko'a cu du ko'a";
    let a = elaborate(&mut LojbanParser::new(), old, &env).unwrap();
    let b = elaborate(&mut LojbanParser::new(), new, &env).unwrap();
    let old_bytes = bound_certificate(&a, 0, old, raw).unwrap();
    // Rebind the legacy envelope to the new exact source, not merely a
    // wrong-source rejection. The inner certificate must not be accepted.
    let mut forged = old_bytes[..24].to_vec();
    forged[12..16].copy_from_slice(&(new.len() as u32).to_le_bytes());
    forged.extend(raw.as_bytes());
    forged.extend(new.as_bytes());
    forged.extend(&old_bytes[24 + raw.len() + old.len()..]);
    assert_eq!(
        verify_bound(&b, 0, new, raw, &forged),
        Err(Verdict::Rejected)
    );
}

#[test]
fn equality_search_exhaustive_three_individual_graphs() {
    let names = ["ko'a", "ko'e", "ko'o"];
    let env = Environment::from_tsv("ko'a\t-\tA\nko'e\t-\tA\nko'o\t-\tA\n").unwrap();
    let edges = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
    let mut count = 0;
    let mut positives = 0;
    for mask in 0..(1 << edges.len()) {
        let mut reachable = [[false; 3]; 3];
        let mut assumptions = vec![];
        for (i, row) in reachable.iter_mut().enumerate() {
            row[i] = true;
        }
        for (i, &(a, b)) in edges.iter().enumerate() {
            if mask & (1 << i) != 0 {
                reachable[a][b] = true;
                reachable[b][a] = true;
                assumptions.push(format!("{} cu du {}", names[a], names[b]));
            }
        }
        // Independent reference: Floyd-Warshall connectivity, not BFS.
        for k in 0..3 {
            for i in 0..3 {
                for j in 0..3 {
                    reachable[i][j] |= reachable[i][k] && reachable[k][j];
                }
            }
        }
        for (i, row) in reachable.iter().enumerate() {
            for (j, &expected) in row.iter().enumerate() {
                let mut source = format!("{} cu du {}", names[i], names[j]);
                for h in assumptions.iter().rev() {
                    source = format!("lo du'u {h} kei cu nibli lo du'u {source} kei");
                }
                let doc = elaborate(&mut LojbanParser::new(), &source, &env)
                    .unwrap_or_else(|e| panic!("{source}: {e:?}"));
                let verdict = if expected {
                    Verdict::Verified
                } else {
                    Verdict::NotFound
                };
                assert_eq!(
                    rust_check(&doc, 0),
                    verdict,
                    "mask {mask}, {i}->{j}: {source}"
                );
                count += 1;
                positives += usize::from(expected);
            }
        }
    }
    assert_eq!((count, positives, count - positives), (576, 534, 42));
}

#[test]
fn equality_search_scope_and_assumption_boundaries() {
    for source in [
        // Reverse both edges, across a quantifier introduced before the premises.
        "ro da zo'u lo du'u ko'e cu du ko'a kei cu nibli lo du'u lo du'u da cu du ko'e kei cu nibli lo du'u ko'a cu du da kei kei",
        // An unrelated inner binder must not move the existing equality endpoints.
        "lo du'u ko'e cu du ko'a kei cu nibli lo du'u ro da zo'u ko'a cu du ko'e kei",
        // A same-type shadowed binder does not hide old hypotheses on parameters.
        "ro da zo'u lo du'u ko'e cu du ko'a kei cu nibli lo du'u ro da zo'u ko'a cu du ko'e kei",
    ] {
        assert_eq!(rust_check(&parse(source),0),Verdict::Verified, "{source}");
    }
    for source in [
        // Outer da is not the newly bound da.
        "ro da zo'u lo du'u ko'a cu du da kei cu nibli lo du'u ro da zo'u da cu du ko'a kei",
        // A disconnected equality from another domain is not an edge.
        "lo du'u ko'i cu du ko'i kei cu nibli lo du'u ko'a cu du ko'e kei",
        // A quantified hypothesis is not an atomic equality assumption.
        "lo du'u ro da zo'u da cu du ko'a kei cu nibli lo du'u ko'a cu du ko'e kei",
        // A prior statement is not a proof assumption.
        "ko'a cu du ko'e .i ko'e cu du ko'a",
    ] {
        let doc = parse(source);
        assert_eq!(
            rust_check(&doc, doc.statements.len() - 1),
            Verdict::NotFound,
            "{source}"
        );
    }
}

#[test]
fn equality_search_four_edge_chain() {
    let names = ["ko'a", "ko'e", "ko'i", "ko'o", "ko'u"];
    let raw = names
        .iter()
        .map(|name| format!("{name}\t-\tA\n"))
        .collect::<String>();
    let env = Environment::from_tsv(&raw).unwrap();
    // Alternating edge directions, with four necessary hops.
    let source = "lo du'u ko'e cu du ko'a kei cu nibli lo du'u lo du'u ko'e cu du ko'i kei cu nibli lo du'u lo du'u ko'o cu du ko'i kei cu nibli lo du'u lo du'u ko'o cu du ko'u kei cu nibli lo du'u ko'a cu du ko'u kei kei kei kei";
    let doc = elaborate(&mut LojbanParser::new(), source, &env).unwrap();
    assert_eq!(rust_check(&doc, 0), Verdict::Verified);
    let bytes = bound_certificate(&doc, 0, source, &raw).unwrap();
    assert_eq!(verify_bound(&doc, 0, source, &raw, &bytes), Ok(()));
}

#[test]
fn equality_certificate_roundtrip_and_version_boundaries() {
    let raw = "ko'a\t-\tA\nko'e\t-\tA\n";
    let env = Environment::from_tsv(raw).unwrap();
    let src = "lo du'u ko'a cu du ko'e kei cu nibli lo du'u ko'e cu du ko'a kei";
    let other = "lo du'u ko'a cu du ko'e kei cu nibli lo du'u ko'a cu du ko'e kei";
    let d = elaborate(&mut LojbanParser::new(), src, &env).unwrap();
    let o = elaborate(&mut LojbanParser::new(), other, &env).unwrap();
    let bytes = bound_certificate(&d, 0, src, raw).unwrap();
    assert_eq!(&bytes[..8], b"LPFLP102");
    assert_eq!(bound_certificate(&d, 0, src, raw).unwrap(), bytes);
    assert_eq!(verify_bound(&d, 0, src, raw, &bytes), Ok(()));
    for i in 0..bytes.len() {
        assert!(verify_bound(&d, 0, src, raw, &bytes[..i]).is_err());
    }
    let core = 24 + raw.len() + src.len();
    let verified = lojban_proof::certificate::verify_v2(&bytes[core..]).unwrap();
    assert!(verified
        .nodes()
        .iter()
        .any(|n| matches!(n, lojban_proof::dependent::Expr::Transport(..))));
    assert_eq!(verified.dependencies()[0].sort, 0);
    let mut bad = bytes.clone();
    bad[..8].copy_from_slice(b"LPFLP101");
    assert!(verify_bound(&d, 0, src, raw, &bad).is_err());
    let mut bad = bytes.clone();
    bad[core..core + 8].copy_from_slice(b"LPCORE01");
    assert!(verify_bound(&d, 0, src, raw, &bad).is_err());
    let mut forged = bytes[..24].to_vec();
    forged[12..16].copy_from_slice(&(other.len() as u32).to_le_bytes());
    forged.extend(raw.as_bytes());
    forged.extend(other.as_bytes());
    forged.extend(&bytes[core..]);
    assert_eq!(
        verify_bound(&o, 0, other, raw, &forged),
        Err(Verdict::Rejected)
    );
    let mut bad = bytes.clone();
    bad.push(0);
    assert!(verify_bound(&d, 0, src, raw, &bad).is_err());
    let unproved = "ko'a cu du ko'e";
    let neg = elaborate(&mut LojbanParser::new(), unproved, &env).unwrap();
    assert_eq!(
        bound_certificate(&neg, 0, unproved, raw),
        Err(Verdict::NotFound)
    );
}

#[test]
fn equality_substitutes_unary_and_binary_predicates_by_position() {
    let env = Environment::from_tsv("ko'a\t-\tA\nko'e\t-\tA\nko'i\t-\tA\nko'o\t-\tB\nko'u\t-\tB\nblanu\t-\tA\nxunre\t-\tA\nprami\t-\tA,B\nbu'e\t-\tA,A\nda\t-\tA\n").unwrap();
    let goal = |hs: &[&str], target: &str| {
        hs.iter().rev().fold(target.to_owned(), |tail, h| {
            format!("lo du'u {h} kei cu nibli lo du'u {tail} kei")
        })
    };
    let yes = [
        goal(&["ko'a cu du ko'e", "ko'a cu blanu"], "ko'e cu blanu"),
        goal(
            &["ko'e cu du ko'a", "ko'i cu du ko'e", "ko'a cu blanu"],
            "ko'i cu blanu",
        ),
        goal(
            &["ko'a cu du ko'e", "ko'o cu du ko'u", "ko'a cu prami ko'o"],
            "ko'e cu prami ko'u",
        ),
        goal(
            &["ko'a cu du ko'e", "ko'a cu bu'e ko'a"],
            "ko'e cu bu'e ko'a",
        ),
        goal(
            &["ko'a cu du ko'e", "ko'a cu bu'e ko'a"],
            "ko'e cu bu'e ko'e",
        ),
        goal(
            &["ko'a cu du ko'e", "ko'a cu blanu", "ko'i cu blanu"],
            "ko'e cu blanu",
        ),
        goal(
            &["ko'a cu du ko'e", "ko'a cu blanu"],
            "ro da zo'u ko'e cu blanu",
        ),
    ];
    for src in yes {
        let src = if src.contains("bu'e") {
            format!("ro bu'e zo'u {src}")
        } else {
            src
        };
        let doc = elaborate(&mut LojbanParser::new(), &src, &env)
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert_eq!(rust_check(&doc, 0), Verdict::Verified, "{src}");
        let core = certificate(&doc, 0).unwrap();
        assert!(core.starts_with(b"LPCORE02"));
        let checked = lojban_proof::certificate::verify_v2(&core).unwrap();
        assert!(checked
            .nodes()
            .iter()
            .any(|n| matches!(n, lojban_proof::dependent::Expr::Transport(..))));
    }
    let no = [
        goal(&["ko'a cu du ko'e","ko'a cu blanu"],"ko'e cu xunre"),
        goal(&["ko'a cu du ko'e","ko'a cu blanu"],"ko'i cu blanu"),
        goal(&["ko'a cu du ko'e","ko'a cu prami ko'o"],"ko'e cu prami ko'u"),
        goal(&["ko'a cu du ko'e","ko'a cu bu'e ko'i"],"ko'i cu bu'e ko'e"),
        goal(&["ko'a cu du ko'e","ro da zo'u da cu blanu"],"ko'e cu blanu"),
        "ko'a cu blanu .i lo du'u ko'a cu du ko'e kei cu nibli lo du'u ko'e cu blanu kei".into(),
        "ro da zo'u lo du'u da cu du ko'a kei cu nibli lo du'u lo du'u da cu blanu kei cu nibli lo du'u ro da zo'u da cu blanu kei kei".into(),
    ];
    for src in no {
        let src = if src.contains("bu'e") {
            format!("ro bu'e zo'u {src}")
        } else {
            src
        };
        let doc = elaborate(&mut LojbanParser::new(), &src, &env)
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
        assert_eq!(
            rust_check(&doc, doc.statements.len() - 1),
            Verdict::NotFound,
            "{src}"
        );
    }
}
