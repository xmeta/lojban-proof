//! Bridge from the restricted profile to the untrusted search and checked core.
use crate::profile::{Formula, MAX_DEPTH};
use lojban_proof::{
    check,
    search::{prove, SearchResult, Witness},
    Rule, Type, MAX_NODES,
};

const MAX_LEAN_BYTES: usize = 65_536;
const MAX_RENDER_DEPTH: usize = 128;

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Failure {
    NotFound,
    Limit,
    CheckerRejected,
    Internal,
    CertificateRejected,
    #[cfg(not(target_arch = "wasm32"))]
    ModelRejected,
    #[cfg(not(target_arch = "wasm32"))]
    NoCountermodel,
}

fn checker_failure(error: lojban_proof::Error) -> Failure {
    match error {
        lojban_proof::Error::Limit => Failure::Limit,
        _ => Failure::CheckerRejected,
    }
}

pub(crate) fn lower(
    formula: &Formula,
    types: &mut Vec<Type>,
    depth: usize,
) -> Result<usize, Failure> {
    if depth >= MAX_DEPTH {
        return Err(Failure::Limit);
    }
    let ty = match formula {
        Formula::Atom(n @ 0..=2) => Type::Atom(u32::from(*n)),
        Formula::Atom(_) => return Err(Failure::Internal),
        Formula::Arrow(a, b) => {
            let a = lower(a, types, depth + 1)?;
            let b = lower(b, types, depth + 1)?;
            Type::Arrow(a, b)
        }
    };
    if types.len() >= MAX_NODES {
        return Err(Failure::Limit);
    }
    let id = types.len();
    types.push(ty);
    Ok(id)
}

struct Output(String);

impl Output {
    fn push(&mut self, text: &str) -> Result<(), Failure> {
        if self.0.len().saturating_add(text.len()) > MAX_LEAN_BYTES {
            return Err(Failure::Limit);
        }
        self.0.push_str(text);
        Ok(())
    }

    fn ty(&mut self, types: &[Type], id: usize, depth: usize) -> Result<(), Failure> {
        if depth >= MAX_RENDER_DEPTH {
            return Err(Failure::Limit);
        }
        match *types.get(id).ok_or(Failure::Internal)? {
            Type::Atom(n @ 0..=2) => self.push(&format!("P{n}")),
            Type::Atom(_) => Err(Failure::Internal),
            Type::Arrow(a, b) => {
                self.push("(")?;
                self.ty(types, a, depth + 1)?;
                self.push(" -> ")?;
                self.ty(types, b, depth + 1)?;
                self.push(")")
            }
        }
    }

    fn term(
        &mut self,
        witness: &Witness,
        id: usize,
        binders: usize,
        depth: usize,
    ) -> Result<(), Failure> {
        if depth >= MAX_RENDER_DEPTH {
            return Err(Failure::Limit);
        }
        let node = *witness.terms.get(id).ok_or(Failure::Internal)?;
        match node.rule {
            Rule::Hyp(index) => {
                let name = binders
                    .checked_sub(index)
                    .and_then(|n| n.checked_sub(1))
                    .ok_or(Failure::Internal)?;
                self.push(&format!("h{name}"))
            }
            Rule::Intro(body) => {
                let Some(Type::Arrow(domain, _)) = witness.types.get(node.ty) else {
                    return Err(Failure::Internal);
                };
                self.push(&format!("(fun (h{binders} : "))?;
                self.ty(&witness.types, *domain, 0)?;
                self.push(") => ")?;
                self.term(witness, body, binders + 1, depth + 1)?;
                self.push(")")
            }
            Rule::Apply(f, a) => {
                self.push("(")?;
                self.term(witness, f, binders, depth + 1)?;
                self.push(" ")?;
                self.term(witness, a, binders, depth + 1)?;
                self.push(")")
            }
        }
    }
}

/// Report source slices separately from the executable Lean output.
pub(crate) fn explain(parsed: &crate::profile::Parsed, source: &str) -> Result<String, Failure> {
    let mut types = Vec::new();
    let goal = lower(&parsed.formula, &mut types, 0)?;
    if types.len() != parsed.spans.len() || parsed.spans[goal] != (0..source.len()) {
        return Err(Failure::Internal);
    }
    let mut out = Output(String::new());
    out.push("id\tbytes\tsource\tir\tlean\n")?;
    for (id, range) in parsed.spans.iter().enumerate() {
        let text = source.get(range.clone()).ok_or(Failure::Internal)?;
        out.push(&format!("{id}\t{range:?}\t{text}\t{:?}\t", types[id]))?;
        out.ty(&types, id, 0)?;
        out.push("\n")?;
    }
    Ok(out.0)
}

/// Map validated FLP-0 occurrences to the actual checked, uninterned goal.
/// Follow edges instead of assuming the two arenas use the same IDs.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn explain_ir(parsed: &crate::profile::Parsed, source: &str) -> Result<String, Failure> {
    use lojban_proof::shared_ir::{lower_implication_goal, Expr};
    let mut types = Vec::new();
    let root = lower(&parsed.formula, &mut types, 0)?;
    if types.len() != parsed.spans.len() || parsed.spans[root] != (0..source.len()) {
        return Err(Failure::Internal);
    }
    let goal = lower_implication_goal(&types, root, &[0, 1, 2]).map_err(shared_error)?;
    let nodes = goal.arena().nodes();
    let mut body = goal.root();
    for _ in goal.atoms() {
        match nodes[body] {
            Expr::Pi(domain, next) if nodes[domain] == Expr::Sort(0) => body = next,
            _ => return Err(Failure::Internal),
        }
    }
    let mut out = Output(String::new());
    out.push("profile\toccurrence\tbytes\tsource\tshared_id\tconstructor\targs\tlocal_depth\n")?;
    let mut stack = vec![(root, body, 0usize)];
    while let Some((id, node, depth)) = stack.pop() {
        let span = &parsed.spans[id];
        let text = source.get(span.clone()).ok_or(Failure::Internal)?;
        let (kind, args) = match (types[id], &nodes[node]) {
            (Type::Atom(a), Expr::Var(index))
                if *index == depth + 2 - a as usize
                    && text == ["broda", "brode", "brodi"][a as usize] =>
            {
                ("Var", index.to_string())
            }
            (Type::Arrow(a, b), Expr::Pi(left, right)) => {
                let x = &parsed.spans[a];
                let y = &parsed.spans[b];
                if source.get(span.start..x.start) != Some("lo du'u ")
                    || source.get(x.end..y.start) != Some(" kei cu nibli lo du'u ")
                    || source.get(y.end..span.end) != Some(" kei")
                {
                    return Err(Failure::Internal);
                }
                stack.push((b, *right, depth + 1));
                stack.push((a, *left, depth));
                ("Pi", format!("{left},{right}"))
            }
            _ => return Err(Failure::Internal),
        };
        out.push(&format!(
            "FLP-0/v1\t{id}\t{span:?}\t{text}\t{node}\t{kind}\t{args}\t{depth}\n"
        ))?;
    }
    Ok(out.0)
}

/// Produce Lean source only after the Rust kernel checks a witness at the
/// original FLP proposition. Success does NOT mean Lean has run.
fn checked_witness(formula: &Formula) -> Result<(Witness, String), Failure> {
    let mut types = Vec::new();
    let goal = lower(formula, &mut types, 0)?;
    let witness = match prove(&types, goal) {
        SearchResult::Found(w) => w,
        SearchResult::NotFound => return Err(Failure::NotFound),
        SearchResult::Limit => return Err(Failure::Limit),
        SearchResult::CheckerRejected(error) => return Err(checker_failure(error)),
        SearchResult::Malformed => {
            return Err(Failure::Internal);
        }
    };
    check(&witness.types, &witness.terms, witness.goal, witness.root).map_err(checker_failure)?;
    // Independently compare the original source-derived formula to the
    // search goal, rather than trusting the search's selected theorem.
    let mut original = Output(String::new());
    original.ty(&types, goal, 0)?;
    let mut selected = Output(String::new());
    selected.ty(&witness.types, witness.goal, 0)?;
    if original.0 != selected.0 || original.0 != formula.lean() {
        return Err(Failure::Internal);
    }
    Ok((witness, original.0))
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn certify(formula: &Formula) -> Result<String, Failure> {
    let (witness, original) = checked_witness(formula)?;
    render_lean(&witness, &original)
}

fn render_lean(witness: &Witness, original: &str) -> Result<String, Failure> {
    let mut out = Output(String::new());
    out.push("set_option warningAsError true\nset_option linter.unusedVariables false\n")?;
    out.push("theorem flpTheorem (P0 P1 P2 : Prop) : ")?;
    out.push(original)?;
    out.push(" := ")?;
    out.term(witness, witness.root, 0, 0)?;
    out.push("\n#print axioms flpTheorem\n")?;
    Ok(out.0)
}

// The envelope binds exact source bytes and an existing LPCORE01 payload.
// This is not publisher authentication; the receiver supplies the intended
// source separately and reparses it before checking the certificate.
const SOURCE_MAGIC: &[u8; 8] = b"LPFLP001";
pub(crate) const MAX_CERT_BYTES: usize =
    16 + crate::profile::MAX_BYTES + lojban_proof::certificate::MAX_BYTES;

fn certificate_error(e: lojban_proof::certificate::Error) -> Failure {
    if e == lojban_proof::certificate::Error::Limit {
        Failure::Limit
    } else {
        Failure::CertificateRejected
    }
}

fn shared_error(e: lojban_proof::shared_ir::Error) -> Failure {
    if e == lojban_proof::shared_ir::Error::Limit {
        Failure::Limit
    } else {
        Failure::CheckerRejected
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn source_certificate(
    parsed: &crate::profile::Parsed,
    source: &str,
) -> Result<Vec<u8>, Failure> {
    if source.len() > crate::profile::MAX_BYTES {
        return Err(Failure::Limit);
    }
    let (w, _) = checked_witness(&parsed.formula)?;
    envelope(parsed, source, &w)
}

/// Lean source and the LPFLP001 envelope from one checked witness, so the
/// browser runs proof search once. Both are produced only after success.
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
pub(crate) fn certify_with_certificate(
    parsed: &crate::profile::Parsed,
    source: &str,
) -> Result<(String, Vec<u8>), Failure> {
    if source.len() > crate::profile::MAX_BYTES {
        return Err(Failure::Limit);
    }
    let (w, original) = checked_witness(&parsed.formula)?;
    Ok((render_lean(&w, &original)?, envelope(parsed, source, &w)?))
}

fn envelope(
    parsed: &crate::profile::Parsed,
    source: &str,
    w: &Witness,
) -> Result<Vec<u8>, Failure> {
    use lojban_proof::{certificate, shared_ir};
    let p = shared_ir::lower_implication(&w.types, &w.terms, w.goal, w.root, &[0, 1, 2])
        .map_err(shared_error)?;
    let core =
        certificate::encode(p.arena().nodes(), &[p.declaration()]).map_err(certificate_error)?;
    let mut out = SOURCE_MAGIC.to_vec();
    out.extend((source.len() as u32).to_le_bytes());
    out.extend((core.len() as u32).to_le_bytes());
    out.extend(source.as_bytes());
    out.extend(core);
    check_source_certificate(parsed, source, &out)?;
    Ok(out)
}

pub(crate) fn check_source_certificate(
    parsed: &crate::profile::Parsed,
    source: &str,
    input: &[u8],
) -> Result<(), Failure> {
    use lojban_proof::{certificate, shared_ir};
    if input.len() > MAX_CERT_BYTES || source.len() > crate::profile::MAX_BYTES {
        return Err(Failure::Limit);
    }
    if input.len() < 16 || !input.starts_with(SOURCE_MAGIC) {
        return Err(Failure::CertificateRejected);
    }
    let n = u32::from_le_bytes(input[8..12].try_into().unwrap()) as usize;
    let c = u32::from_le_bytes(input[12..16].try_into().unwrap()) as usize;
    if n > crate::profile::MAX_BYTES || c > certificate::MAX_BYTES {
        return Err(Failure::Limit);
    }
    // Bounds above make these additions safe on supported targets.
    if input.len() != 16 + n + c || input[16..16 + n] != *source.as_bytes() {
        return Err(Failure::CertificateRejected);
    }
    let mut types = Vec::new();
    let goal = lower(&parsed.formula, &mut types, 0)?;
    if types.len() != parsed.spans.len()
        || parsed.spans[goal] != (0..source.len())
        || parsed.spans.iter().any(|s| source.get(s.clone()).is_none())
    {
        return Err(Failure::Internal);
    }
    let expected =
        shared_ir::lower_implication_goal(&types, goal, &[0, 1, 2]).map_err(shared_error)?;
    let checked = certificate::verify(&input[16 + n..]).map_err(certificate_error)?;
    if !checked
        .matches_implication_goal(&expected)
        .map_err(certificate_error)?
    {
        return Err(Failure::CertificateRejected);
    }
    Ok(())
}

/// All eight assignments for the fixed FLP-0 vocabulary.
pub(crate) fn find_model(formula: &Formula) -> Result<lojban_proof::countermodel::Search, Failure> {
    use lojban_proof::countermodel::{find, Error};
    let mut types = Vec::new();
    let goal = lower(formula, &mut types, 0)?;
    find(&types, goal, &[0, 1, 2], 8).map_err(|e| match e {
        Error::Limit => Failure::Limit,
        _ => Failure::Internal,
    })
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn countermodel(formula: &Formula) -> Result<String, Failure> {
    use lojban_proof::countermodel::Search;
    match find_model(formula)? {
        Search::RefutedWithModel(model) => {
            let mut out = String::from("REFUTED_WITH_MODEL\n");
            for (a, value) in model {
                out.push_str(&format!("P{a}={value}\n"));
            }
            Ok(out)
        }
        Search::NoCountermodelWithinBound => Ok("NO_COUNTERMODEL_WITHIN_BOUND\n".into()),
        Search::Limit => Err(Failure::Limit),
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn model_error(e: lojban_proof::countermodel::Error) -> Failure {
    use lojban_proof::countermodel::Error;
    match e {
        Error::Limit => Failure::Limit,
        Error::InvalidModel => Failure::ModelRejected,
        Error::InvalidGoal(_) | Error::Unsupported | Error::CheckerDisagreement => {
            Failure::Internal
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn model_artifact(formula: &Formula) -> Result<Vec<u8>, Failure> {
    use lojban_proof::{countermodel, shared_ir};
    let mut types = Vec::new();
    let root = lower(formula, &mut types, 0)?;
    let goal = shared_ir::lower_implication_goal(&types, root, &[0, 1, 2]).map_err(shared_error)?;
    match countermodel::find(&types, root, &[0, 1, 2], 8).map_err(model_error)? {
        countermodel::Search::RefutedWithModel(model) => {
            countermodel::encode_artifact(&goal, &[], &model).map_err(model_error)
        }
        countermodel::Search::NoCountermodelWithinBound => Err(Failure::NoCountermodel),
        countermodel::Search::Limit => Err(Failure::Limit),
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn check_model_artifact(formula: &Formula, bytes: &[u8]) -> Result<(), Failure> {
    use lojban_proof::{countermodel, shared_ir};
    let mut types = Vec::new();
    let root = lower(formula, &mut types, 0)?;
    let goal = shared_ir::lower_implication_goal(&types, root, &[0, 1, 2]).map_err(shared_error)?;
    countermodel::verify_artifact(&goal, &[], bytes).map_err(model_error)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explanation_checks_spans_and_never_proves() {
        let mut parsed = crate::profile::Parsed {
            formula: Formula::Atom(0),
            spans: vec![0..5],
        };
        assert_eq!(
            explain(&parsed, "broda").unwrap(),
            "id\tbytes\tsource\tir\tlean\n0\t0..5\tbroda\tAtom(0)\tP0\n"
        );
        parsed.spans.clear();
        assert_eq!(explain(&parsed, "broda"), Err(Failure::Internal));
    }

    #[test]
    fn shared_trace_tracks_occurrences_and_rejects_misbound_spans() {
        let source = "lo du'u broda kei cu nibli lo du'u broda kei";
        let mut parsed = crate::profile::Parsed {
            formula: arrow(Formula::Atom(0), Formula::Atom(0)),
            spans: vec![8..13, 35..40, 0..44],
        };
        let report = explain_ir(&parsed, source).unwrap();
        assert_eq!(report, explain_ir(&parsed, source).unwrap());
        assert!(report.contains("8..13\tbroda\t0\tVar\t2\t0\n"));
        assert!(report.contains("35..40\tbroda\t1\tVar\t3\t1\n"));
        assert_eq!(
            explain_ir(&parsed, &source.replace("broda", "brodi")),
            Err(Failure::Internal)
        );
        parsed.spans.swap(0, 1);
        assert_eq!(explain_ir(&parsed, source), Err(Failure::Internal));
        parsed.spans[0] = 8..13;
        parsed.spans[1] = 35..usize::MAX;
        assert_eq!(explain_ir(&parsed, source), Err(Failure::Internal));
        parsed.spans.pop();
        assert_eq!(explain_ir(&parsed, source), Err(Failure::Internal));
    }

    #[test]
    fn checker_limits_are_distinct_from_rejections() {
        use lojban_proof::Error::*;
        assert_eq!(checker_failure(Limit), Failure::Limit);
        for error in [Unbound, TypeMismatch, Malformed] {
            assert_eq!(checker_failure(error), Failure::CheckerRejected);
        }
    }

    fn arrow(a: Formula, b: Formula) -> Formula {
        Formula::Arrow(Box::new(a), Box::new(b))
    }

    #[test]
    fn identity_and_original_goal() {
        let f = arrow(Formula::Atom(0), Formula::Atom(0));
        let s = certify(&f).unwrap();
        assert!(s.contains(": (P0 -> P0) := (fun (h0 : P0) => h0)\n"));
        assert!(s.ends_with("#print axioms flpTheorem\n"));
    }

    #[test]
    fn source_certificate_recheck_and_bounded_mutations() {
        // Synthetic event tests separately validate the parser's spans.
        // End-to-end tests use the real pinned PEG.
        let src = "lo du'u broda kei cu nibli lo du'u broda kei";
        let other = "lo du'u brode kei cu nibli lo du'u brode kei";
        let parsed = |atom| crate::profile::Parsed {
            formula: arrow(Formula::Atom(atom), Formula::Atom(atom)),
            spans: vec![8..13, 35..40, 0..src.len()],
        };
        let p = parsed(0);
        let cert = source_certificate(&p, src).unwrap();
        assert_eq!(source_certificate(&p, src).unwrap(), cert);
        // The browser's single-search path yields the same Lean and bytes.
        let lean = certify(&p.formula).unwrap();
        assert_eq!(certify_with_certificate(&p, src), Ok((lean, cert.clone())));
        assert_eq!(check_source_certificate(&p, src, &cert), Ok(()));
        let other_cert = source_certificate(&parsed(1), other).unwrap();
        assert_eq!(
            check_source_certificate(&p, src, &other_cert),
            Err(Failure::CertificateRejected)
        );
        let mut forged = other_cert.clone();
        forged[16..16 + src.len()].copy_from_slice(src.as_bytes());
        assert_eq!(
            check_source_certificate(&p, src, &forged),
            Err(Failure::CertificateRejected)
        );
        for len in 0..cert.len() {
            assert!(
                check_source_certificate(&p, src, &cert[..len]).is_err(),
                "length={len}"
            );
        }
        let mut bad = cert.clone();
        bad.push(0);
        assert!(check_source_certificate(&p, src, &bad).is_err());
        let mut bad = cert.clone();
        bad[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(check_source_certificate(&p, src, &bad), Err(Failure::Limit));
        let mut bad = cert.clone();
        bad[12..16].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(check_source_certificate(&p, src, &bad), Err(Failure::Limit));
        let mut bad = cert.clone();
        bad[7] = b'2';
        assert_eq!(
            check_source_certificate(&p, src, &bad),
            Err(Failure::CertificateRejected)
        );
        let mut bad = cert.clone();
        bad[16] = 255;
        assert_eq!(
            check_source_certificate(&p, src, &bad),
            Err(Failure::CertificateRejected)
        );
        let mut bad = cert.clone();
        let end = bad.len();
        bad[end - 4..].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(check_source_certificate(&p, src, &bad).is_err());
        assert_eq!(
            check_source_certificate(&p, src, &vec![0; MAX_CERT_BYTES + 1]),
            Err(Failure::Limit)
        );
        let no_proof = crate::profile::Parsed {
            formula: arrow(Formula::Atom(0), Formula::Atom(1)),
            spans: vec![8..13, 35..40, 0..src.len()],
        };
        assert_eq!(source_certificate(&no_proof, src), Err(Failure::NotFound));
        assert_eq!(
            certify_with_certificate(&no_proof, src),
            Err(Failure::NotFound)
        );
    }

    #[test]
    fn no_proof_is_not_a_theorem() {
        assert_eq!(
            certify(&arrow(Formula::Atom(0), Formula::Atom(1))),
            Err(Failure::NotFound)
        );
        assert_eq!(certify(&Formula::Atom(3)), Err(Failure::Internal));
    }

    #[test]
    fn finite_model_mode_is_separate_from_proof_search() {
        let p = || Formula::Atom(0);
        let q = || Formula::Atom(1);
        assert_eq!(
            countermodel(&arrow(p(), q())).unwrap(),
            "REFUTED_WITH_MODEL\nP0=true\nP1=false\nP2=false\n"
        );
        assert_eq!(
            countermodel(&arrow(p(), p())).unwrap(),
            "NO_COUNTERMODEL_WITHIN_BOUND\n"
        );
        let peirce = arrow(arrow(arrow(p(), q()), p()), p());
        assert_eq!(
            countermodel(&peirce).unwrap(),
            "NO_COUNTERMODEL_WITHIN_BOUND\n"
        );
        assert!(certify(&peirce).is_err());
    }

    #[test]
    fn portable_model_mode_is_separate_from_proof_search() {
        let formula = arrow(Formula::Atom(0), Formula::Atom(1));
        let artifact = model_artifact(&formula).unwrap();
        assert_eq!(model_artifact(&formula).unwrap(), artifact);
        assert_eq!(check_model_artifact(&formula, &artifact), Ok(()));
        assert_eq!(
            check_model_artifact(&Formula::Atom(1), &artifact),
            Err(Failure::ModelRejected)
        );
        let identity = arrow(Formula::Atom(0), Formula::Atom(0));
        assert_eq!(model_artifact(&identity), Err(Failure::NoCountermodel));
        assert_eq!(
            model_error(lojban_proof::countermodel::Error::Limit),
            Failure::Limit
        );
        let mut corrupt = artifact;
        corrupt.push(0);
        assert_eq!(
            check_model_artifact(&formula, &corrupt),
            Err(Failure::ModelRejected)
        );
    }

    #[test]
    fn composition_and_binders() {
        let p = || Formula::Atom(0);
        let q = || Formula::Atom(1);
        let r = || Formula::Atom(2);
        let f = arrow(arrow(q(), r()), arrow(arrow(p(), q()), arrow(p(), r())));
        let s = certify(&f).unwrap();
        assert!(s.contains(": ((P1 -> P2) -> ((P0 -> P1) -> (P0 -> P2))) :="));
        assert!(s.contains("(h0 (h1 h2))"));
    }

    #[test]
    fn resource_bounds() {
        let mut f = Formula::Atom(1);
        for _ in 0..MAX_DEPTH {
            f = arrow(Formula::Atom(0), f);
        }
        assert_eq!(certify(&f), Err(Failure::Limit));
        let mut out = Output(String::new());
        out.push(&"x".repeat(MAX_LEAN_BYTES)).unwrap();
        assert_eq!(out.push("x"), Err(Failure::Limit));
        assert_eq!(out.0.len(), MAX_LEAN_BYTES);
        // A small, heavily shared type DAG can expand exponentially.
        let mut types = vec![Type::Atom(0)];
        for i in 0..20 {
            types.push(Type::Arrow(i, i));
        }
        assert_eq!(Output(String::new()).ty(&types, 20, 0), Err(Failure::Limit));
    }
}
