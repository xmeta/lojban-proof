//! Bounded canonical certificates: LPCORE01 (Pi), LPCORE02 (Pi + equality).
//! No postulates, external references, or stored verification flags.
use crate::dependent::{self, Definition, Expr, Id};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const MAGIC: &[u8; 8] = b"LPCORE01";
const MAGIC_V2: &[u8; 8] = b"LPCORE02";
const MAX: usize = 4096;
const DEPTH: usize = 96;
const WORK: usize = 1_000_000;
pub const MAX_BYTES: usize = 16 + MAX * 9 + MAX * 8;
pub const MAX_BYTES_V2: usize = 16 + MAX * 13 + MAX * 8;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Limit,
    Malformed,
    NonCanonical,
    Kernel(dependent::Error),
}

fn kernel(e: dependent::Error) -> Error {
    if e == dependent::Error::Limit {
        Error::Limit
    } else {
        Error::Kernel(e)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Dependency {
    /// Sort of the declaration's type. Zero means a proved proposition.
    pub sort: u32,
    /// Prior declaration ordinals referenced in the type or value.
    pub direct: Vec<usize>,
    /// All recursively referenced prior declarations, sorted.
    pub transitive: Vec<usize>,
}

#[derive(Debug)]
pub struct Verified {
    nodes: Vec<Expr>,
    definitions: Vec<Definition>,
    dependencies: Vec<Dependency>,
    extended: bool,
}

impl Verified {
    pub fn nodes(&self) -> &[Expr] {
        &self.nodes
    }
    pub fn definitions(&self) -> &[Definition] {
        &self.definitions
    }
    pub fn dependencies(&self) -> &[Dependency] {
        &self.dependencies
    }

    /// Match the single theorem in this certificate against an independently
    /// elaborated closed implication goal. This is exact structural equality
    /// after canonical renumbering, not definitional equality or proof search.
    /// A checked certificate for a different theorem is not a match.
    pub fn matches_implication_goal(&self, goal: &crate::shared_ir::ClosedGoal) -> R<bool> {
        if self.definitions.len() != 1 || self.dependencies[0].sort != 0 {
            return Ok(false);
        }
        Ok(
            canonical_root(&self.nodes, self.definitions[0].ty, self.extended)?
                == canonical_root(goal.arena().nodes(), goal.root(), self.extended)?,
        )
    }

    /// Compare to a closed, independently lowered proposition from any
    /// frontend. Validate the supplied arena and its Prop type before
    /// structural canonicalization. No search or proof synthesis.
    pub fn matches_closed_goal(&self, nodes: &[Expr], root: Id) -> R<bool> {
        if nodes.len() >= MAX {
            return Err(Error::Limit);
        }
        if root >= nodes.len() {
            return Err(Error::Malformed);
        }
        let mut goal = nodes.to_vec();
        let prop = goal.len();
        goal.push(Expr::Sort(0));
        dependent::check(
            &goal,
            &[Definition {
                ty: prop,
                value: root,
            }],
        )
        .map_err(kernel)?;
        if self.definitions.len() != 1 || self.dependencies[0].sort != 0 {
            return Ok(false);
        }
        Ok(
            canonical_root(&self.nodes, self.definitions[0].ty, self.extended)?
                == canonical_root(nodes, root, self.extended)?,
        )
    }

    /// Exact structural type matches in this checked, canonical environment.
    /// This is not conversion, unification, or a proof-search decision.
    pub fn matching_theorems(&self, declaration: usize) -> R<Vec<usize>> {
        let ty = self
            .definitions
            .get(declaration)
            .ok_or(Error::Malformed)?
            .ty;
        Ok(self
            .definitions
            .iter()
            .enumerate()
            .filter_map(|(i, d)| (d.ty == ty && self.dependencies[i].sort == 0).then_some(i))
            .collect())
    }

    /// The declaration itself and every transitive dependent, in order.
    /// The result is an invalidation set, never a cached verification result.
    pub fn affected_by(&self, declaration: usize) -> R<Vec<usize>> {
        if declaration >= self.definitions.len() {
            return Err(Error::Malformed);
        }
        Ok(self
            .dependencies
            .iter()
            .enumerate()
            .filter_map(|(i, d)| {
                (i == declaration || d.transitive.binary_search(&declaration).is_ok()).then_some(i)
            })
            .collect())
    }

    /// Extract only the selected declaration and its type/value dependency
    /// closure, preserving the relative order of referenced declarations.
    /// Global ordinals are remapped; the resulting standalone canonical
    /// certificate is checked again from an empty environment.
    pub fn dependency_certificate(&self, declaration: usize) -> R<Vec<u8>> {
        let dependency = self.dependencies.get(declaration).ok_or(Error::Malformed)?;
        let mut selected = dependency.transitive.clone();
        selected.push(declaration);
        let defs: Vec<_> = selected
            .into_iter()
            .map(|old| (old, self.definitions[old]))
            .collect();
        encode_selected(&self.nodes, self.definitions.len(), &defs, self.extended)
    }

    /// Emit a Lean candidate using only checked structural nodes and
    /// generated identifiers. This does not execute Lean. V2 equality
    /// witnesses are rendered structurally, not regenerated by tactics.
    pub fn lean_candidate(&self) -> R<String> {
        let mut out = String::from(
            "set_option linter.unusedVariables false\nset_option maxHeartbeats 100000\n",
        );
        if self.extended {
            // Rust definitions, including proof-valued definitions, unfold
            // in conversion. Preserve transparency in the Lean candidate.
            out.push_str("set_option debug.skipKernelTC false\nset_option linter.defProp false\n");
        }
        let mut fuel = WORK;
        for (i, d) in self.definitions.iter().enumerate() {
            let kind = if !self.extended && self.dependencies[i].sort == 0 {
                "theorem"
            } else {
                "def"
            };
            writeln!(&mut out, "{kind} lp{i} :").map_err(|_| Error::Malformed)?;
            render(&self.nodes, d.ty, 0, 0, &mut fuel, &mut out)?;
            out.push_str(" :=\n");
            render(&self.nodes, d.value, 0, 0, &mut fuel, &mut out)?;
            writeln!(&mut out, "\n#print axioms lp{i}").map_err(|_| Error::Malformed)?;
            if out.len() > MAX_LEAN_BYTES {
                return Err(Error::Limit);
            }
        }
        Ok(out)
    }
}

/// Errors when exporting a named public theorem from a checked library.
/// A standalone LPCORE01 certificate cannot represent external assumptions.
#[derive(Debug, PartialEq, Eq)]
pub enum LinkedCertificateError {
    UnknownName,
    Private,
    NotTheorem,
    Assumptions,
    PrivateDependency,
    Certificate(Error),
    /// A checked certificate is not the exact canonical selected closure.
    Mismatch,
}

/// Export the selected public theorem and its transitive type/value
/// dependency closure, in dependency order, without unrelated declarations.
/// The target is the last definition. Explicitly refuse postulates and
/// private dependencies; this API does not authorize publishing them.
/// The standalone certificate is rechecked in an empty environment.
/// LPCORE01 itself does not encode module names, versions or lock hashes.
pub fn export_linked_theorem(
    library: &crate::library::Linked,
    module: &str,
    item: &str,
) -> Result<Vec<u8>, LinkedCertificateError> {
    use crate::{dependent::Declaration, trust::Kind};
    use LinkedCertificateError as E;
    let ordinal = library.lookup(module, item).ok_or(E::UnknownName)?;
    let entry = &library.report().entries()[ordinal];
    if !library.names()[ordinal].public {
        return Err(E::Private);
    }
    if entry.kind != Kind::Theorem {
        return Err(E::NotTheorem);
    }
    if !entry.assumptions.is_empty() {
        return Err(E::Assumptions);
    }
    let mut selected = Vec::new();
    for old in entry.transitive.iter().copied().chain([ordinal]) {
        if !library.names()[old].public {
            return Err(E::PrivateDependency);
        }
        let Declaration::Definition(d) = library.declarations()[old] else {
            return Err(E::Assumptions);
        };
        selected.push((old, d));
    }
    encode_selected(
        library.nodes(),
        library.declarations().len(),
        &selected,
        false,
    )
    .map_err(E::Certificate)
}

/// Recheck the submitted certificate independently, then require exact
/// canonical bytes for the receiver's own checked snapshot and named
/// theorem. This is identity of the structural closure, not authentication
/// or a claim that distinct snapshots with identical closures are different.
pub fn verify_linked_theorem(
    library: &crate::library::Linked,
    module: &str,
    item: &str,
    input: &[u8],
) -> Result<Verified, LinkedCertificateError> {
    let checked = verify(input).map_err(LinkedCertificateError::Certificate)?;
    let expected = export_linked_theorem(library, module, item)?;
    if expected != input {
        return Err(LinkedCertificateError::Mismatch);
    }
    Ok(checked)
}

/// The versioned envelope binds the standalone theorem certificate to
/// the receiver's exact library lock and qualified theorem name.
const LINKED_BOUND_MAGIC: &[u8; 8] = b"LPLTHM01";
const LINKED_BOUND_HEADER: usize = 24;
pub const MAX_LINKED_BOUND_BYTES: usize = LINKED_BOUND_HEADER
    + crate::library::MAX_LOCK_BYTES
    + 2 * crate::library::MAX_NAME_BYTES
    + MAX_BYTES;

#[derive(Debug, PartialEq, Eq)]
pub enum BoundLinkedCertificateError {
    Limit,
    Malformed,
    IdentityMismatch,
    Lock(crate::library::Error),
    Certificate(LinkedCertificateError),
}

/// Export an exact-snapshot-bound certificate. The original LPCORE01
/// proof remains unchanged; this is not a signature or a publisher claim.
pub fn export_bound_linked_theorem(
    library: &crate::library::Linked,
    module: &str,
    item: &str,
) -> Result<Vec<u8>, BoundLinkedCertificateError> {
    use BoundLinkedCertificateError as E;
    let core = export_linked_theorem(library, module, item).map_err(E::Certificate)?;
    let lock = crate::library::encode_lock(library.lock()).map_err(E::Lock)?;
    // All four fields are bounded by the existing checked formats.
    let mut out = Vec::with_capacity(
        LINKED_BOUND_HEADER + lock.len() + module.len() + item.len() + core.len(),
    );
    out.extend_from_slice(LINKED_BOUND_MAGIC);
    for len in [lock.len(), module.len(), item.len(), core.len()] {
        out.extend_from_slice(&(len as u32).to_le_bytes());
    }
    out.extend_from_slice(&lock);
    out.extend_from_slice(module.as_bytes());
    out.extend_from_slice(item.as_bytes());
    out.extend_from_slice(&core);
    Ok(out)
}

/// The receiver independently supplies a checked snapshot and target.
/// Never select a snapshot, theorem or file using envelope contents.
pub fn verify_bound_linked_theorem(
    library: &crate::library::Linked,
    module: &str,
    item: &str,
    input: &[u8],
) -> Result<Verified, BoundLinkedCertificateError> {
    use crate::library::{MAX_LOCK_BYTES, MAX_NAME_BYTES};
    use BoundLinkedCertificateError as E;
    if input.len() > MAX_LINKED_BOUND_BYTES {
        return Err(E::Limit);
    }
    if !input.starts_with(LINKED_BOUND_MAGIC) {
        return Err(E::Malformed);
    }
    let mut pos = LINKED_BOUND_MAGIC.len();
    let mut lengths = [0usize; 4];
    for (len, max) in
        lengths
            .iter_mut()
            .zip([MAX_LOCK_BYTES, MAX_NAME_BYTES, MAX_NAME_BYTES, MAX_BYTES])
    {
        *len = get(input, &mut pos).map_err(|_| E::Malformed)? as usize;
        if *len > max {
            return Err(E::Limit);
        }
        if *len == 0 {
            return Err(E::Malformed);
        }
    }
    let mut rest = input.get(pos..).ok_or(E::Malformed)?;
    let mut fields = [&[][..]; 4];
    for (field, len) in fields.iter_mut().zip(lengths) {
        (*field, rest) = rest.split_at_checked(len).ok_or(E::Malformed)?;
    }
    if !rest.is_empty() {
        return Err(E::Malformed);
    }
    let expected_lock = crate::library::encode_lock(library.lock()).map_err(E::Lock)?;
    if fields[0] != expected_lock || fields[1] != module.as_bytes() || fields[2] != item.as_bytes()
    {
        return Err(E::IdentityMismatch);
    }
    verify_linked_theorem(library, module, item, fields[3]).map_err(E::Certificate)
}

// The callers supply a dependency-closed selection from a checked arena,
// sorted by original declaration ordinal. Recheck after remapping; no
// assertion or cached trust report is carried into the new certificate.
fn encode_selected(
    nodes: &[Expr],
    count: usize,
    selected: &[(usize, Definition)],
    extended: bool,
) -> R<Vec<u8>> {
    let mut globals = vec![None; count];
    for (new, &(old, _)) in selected.iter().enumerate() {
        globals[old] = Some(new);
    }
    let mut c = Canon {
        old: nodes,
        mapped: vec![None; nodes.len()],
        nodes: Vec::new(),
        intern: BTreeMap::new(),
        globals: Some(&globals),
        extended,
    };
    let mut defs = Vec::new();
    for &(_, d) in selected {
        defs.push(Definition {
            ty: c.visit(d.ty, 0)?,
            value: c.visit(d.value, 0)?,
        });
    }
    encode_version(&c.nodes, &defs, extended)
}

type R<T> = Result<T, Error>;
const MAX_LEAN_BYTES: usize = 65_536;

fn render(
    nodes: &[Expr],
    id: Id,
    scope: usize,
    depth: usize,
    fuel: &mut usize,
    out: &mut String,
) -> R<()> {
    charge(fuel)?;
    if depth >= DEPTH || out.len() > MAX_LEAN_BYTES {
        return Err(Error::Limit);
    }
    match nodes[id] {
        Expr::Sort(n) => write!(out, "(Sort {n})").map_err(|_| Error::Malformed)?,
        Expr::Var(n) => {
            let n = scope
                .checked_sub(n)
                .and_then(|n| n.checked_sub(1))
                .ok_or(Error::Malformed)?;
            write!(out, "x{n}").map_err(|_| Error::Malformed)?;
        }
        Expr::Global(g) => write!(out, "lp{g}").map_err(|_| Error::Malformed)?,
        Expr::Pi(a, b) | Expr::Lam(a, b) => {
            let (start, end) = if matches!(nodes[id], Expr::Pi(..)) {
                ("∀", ", ")
            } else {
                ("fun", " => ")
            };
            write!(out, "({start} (x{scope} : ").map_err(|_| Error::Malformed)?;
            render(nodes, a, scope, depth + 1, fuel, out)?;
            out.push(')');
            out.push_str(end);
            render(nodes, b, scope + 1, depth + 1, fuel, out)?;
            out.push(')');
        }
        Expr::Eq(a, b) => {
            out.push_str("(Eq ");
            render(nodes, a, scope, depth + 1, fuel, out)?;
            out.push(' ');
            render(nodes, b, scope, depth + 1, fuel, out)?;
            out.push(')');
        }
        Expr::Refl(a) => {
            out.push_str("(Eq.refl ");
            render(nodes, a, scope, depth + 1, fuel, out)?;
            out.push(')');
        }
        Expr::Transport(m, b, p) => {
            // The new Lean-only binder must not change the de Bruijn scope
            // used when rendering m. Its name is disjoint from xN and lpN.
            // Nested motives may reuse lpz: no input node can reference it.
            out.push_str("(Eq.rec (motive := fun lpz _ => (");
            render(nodes, m, scope, depth + 1, fuel, out)?;
            out.push_str(" lpz)) ");
            render(nodes, b, scope, depth + 1, fuel, out)?;
            out.push(' ');
            render(nodes, p, scope, depth + 1, fuel, out)?;
            out.push(')');
        }
        Expr::App(a, b) => {
            out.push('(');
            render(nodes, a, scope, depth + 1, fuel, out)?;
            out.push(' ');
            render(nodes, b, scope, depth + 1, fuel, out)?;
            out.push(')');
        }
    }
    if out.len() > MAX_LEAN_BYTES {
        return Err(Error::Limit);
    }
    Ok(())
}

fn word(n: usize) -> R<u32> {
    u32::try_from(n).map_err(|_| Error::Limit)
}

fn record(e: Expr, extended: bool) -> R<(u8, u32, u32, u32)> {
    Ok(match e {
        Expr::Sort(n) => (0, n, 0, 0),
        Expr::Var(n) => (1, word(n)?, 0, 0),
        Expr::Global(n) => (2, word(n)?, 0, 0),
        Expr::Pi(a, b) => (3, word(a)?, word(b)?, 0),
        Expr::Lam(a, b) => (4, word(a)?, word(b)?, 0),
        Expr::App(a, b) => (5, word(a)?, word(b)?, 0),
        Expr::Eq(a, b) if extended => (6, word(a)?, word(b)?, 0),
        Expr::Refl(a) if extended => (7, word(a)?, 0, 0),
        Expr::Transport(m, b, p) if extended => (8, word(m)?, word(b)?, word(p)?),
        Expr::Eq(..) | Expr::Refl(_) | Expr::Transport(..) => return Err(Error::Malformed),
    })
}

struct Canon<'a> {
    old: &'a [Expr],
    mapped: Vec<Option<Id>>,
    nodes: Vec<Expr>,
    intern: BTreeMap<(u8, u32, u32, u32), Id>,
    globals: Option<&'a [Option<usize>]>,
    extended: bool,
}

impl Canon<'_> {
    fn visit(&mut self, id: Id, depth: usize) -> R<Id> {
        if depth >= DEPTH {
            return Err(Error::Limit);
        }
        if let Some(n) = self.mapped[id] {
            return Ok(n);
        }
        let expr = match self.old[id] {
            Expr::Pi(a, b) => Expr::Pi(self.visit(a, depth + 1)?, self.visit(b, depth + 1)?),
            Expr::Lam(a, b) => Expr::Lam(self.visit(a, depth + 1)?, self.visit(b, depth + 1)?),
            Expr::App(a, b) => Expr::App(self.visit(a, depth + 1)?, self.visit(b, depth + 1)?),
            Expr::Eq(a, b) if self.extended => {
                Expr::Eq(self.visit(a, depth + 1)?, self.visit(b, depth + 1)?)
            }
            Expr::Refl(a) if self.extended => Expr::Refl(self.visit(a, depth + 1)?),
            Expr::Transport(m, b, p) if self.extended => Expr::Transport(
                self.visit(m, depth + 1)?,
                self.visit(b, depth + 1)?,
                self.visit(p, depth + 1)?,
            ),
            Expr::Global(g) if self.globals.is_some() => Expr::Global(
                self.globals
                    .and_then(|map| map.get(g))
                    .copied()
                    .flatten()
                    .ok_or(Error::Malformed)?,
            ),
            e => e,
        };
        let key = record(expr, self.extended)?;
        let n = *self.intern.entry(key).or_insert_with(|| {
            let n = self.nodes.len();
            self.nodes.push(expr);
            n
        });
        self.mapped[id] = Some(n);
        Ok(n)
    }
}

// Both callers use checked, backward-edge arenas. Canonicalize the root
// alone so proof-only nodes and sharing cannot affect the type comparison.
fn canonical_root(nodes: &[Expr], root: Id, extended: bool) -> R<(Vec<Expr>, Id)> {
    let mut c = Canon {
        old: nodes,
        mapped: vec![None; nodes.len()],
        nodes: Vec::new(),
        intern: BTreeMap::new(),
        globals: None,
        extended,
    };
    let root = c.visit(root, 0)?;
    Ok((c.nodes, root))
}

fn normalize(
    nodes: &[Expr],
    definitions: &[Definition],
    extended: bool,
) -> R<(Vec<Expr>, Vec<Definition>)> {
    // Check before dropping any nodes or changing the representation.
    if definitions.is_empty() {
        return Err(Error::Malformed);
    }
    dependent::check(nodes, definitions).map_err(kernel)?;
    let mut c = Canon {
        old: nodes,
        mapped: vec![None; nodes.len()],
        nodes: Vec::new(),
        intern: BTreeMap::new(),
        globals: None,
        extended,
    };
    let mut ds = Vec::new();
    for d in definitions {
        ds.push(Definition {
            ty: c.visit(d.ty, 0)?,
            value: c.visit(d.value, 0)?,
        });
    }
    Ok((c.nodes, ds))
}

fn put(out: &mut Vec<u8>, n: u32) {
    out.extend(n.to_le_bytes());
}

fn bytes(nodes: &[Expr], definitions: &[Definition], extended: bool) -> R<Vec<u8>> {
    let mut out = if extended { MAGIC_V2 } else { MAGIC }.to_vec();
    put(&mut out, word(nodes.len())?);
    put(&mut out, word(definitions.len())?);
    for &e in nodes {
        let (tag, a, b, c) = record(e, extended)?;
        out.push(tag);
        put(&mut out, a);
        put(&mut out, b);
        if extended {
            put(&mut out, c);
        }
    }
    for d in definitions {
        put(&mut out, word(d.ty)?);
        put(&mut out, word(d.value)?);
    }
    Ok(out)
}

fn charge(fuel: &mut usize) -> R<()> {
    *fuel = fuel.checked_sub(1).ok_or(Error::Limit)?;
    Ok(())
}

fn audit(nodes: &[Expr], definitions: &[Definition], extended: bool) -> R<Vec<Dependency>> {
    let sorts = dependent::check_classified(nodes, definitions).map_err(kernel)?;
    let mut out: Vec<Dependency> = Vec::new();
    let mut fuel = WORK;
    for (ordinal, (d, sort)) in definitions.iter().zip(sorts).enumerate() {
        let mut seen = vec![false; nodes.len()];
        let mut stack = vec![d.ty, d.value];
        let mut direct = BTreeSet::new();
        while let Some(id) = stack.pop() {
            charge(&mut fuel)?;
            if std::mem::replace(&mut seen[id], true) {
                continue;
            }
            match nodes[id] {
                Expr::Global(g) => {
                    if g >= ordinal {
                        return Err(Error::Malformed);
                    }
                    direct.insert(g);
                }
                Expr::Pi(a, b) | Expr::Lam(a, b) | Expr::App(a, b) => stack.extend([a, b]),
                Expr::Eq(a, b) if extended => stack.extend([a, b]),
                Expr::Refl(a) if extended => stack.push(a),
                Expr::Transport(m, b, p) if extended => stack.extend([m, b, p]),
                Expr::Eq(..) | Expr::Refl(_) | Expr::Transport(..) => return Err(Error::Malformed),
                _ => {}
            }
        }
        let mut transitive = direct.clone();
        for &g in &direct {
            for &prior in &out[g].transitive {
                charge(&mut fuel)?;
                transitive.insert(prior);
            }
        }
        out.push(Dependency {
            sort,
            direct: direct.into_iter().collect(),
            transitive: transitive.into_iter().collect(),
        });
    }
    Ok(out)
}

/// Serialize checked declarations in canonical structural form. The output
/// is checked again, including dependency audit, before being released.
pub fn encode(nodes: &[Expr], definitions: &[Definition]) -> R<Vec<u8>> {
    encode_version(nodes, definitions, false)
}

/// Explicit equality-capable format. Does not change the legacy encoder.
pub fn encode_v2(nodes: &[Expr], definitions: &[Definition]) -> R<Vec<u8>> {
    encode_version(nodes, definitions, true)
}

fn encode_version(nodes: &[Expr], definitions: &[Definition], extended: bool) -> R<Vec<u8>> {
    let (nodes, definitions) = normalize(nodes, definitions, extended)?;
    audit(&nodes, &definitions, extended)?;
    bytes(&nodes, &definitions, extended)
}

fn get(input: &[u8], pos: &mut usize) -> R<u32> {
    let end = *pos + 4;
    let word = input.get(*pos..end).ok_or(Error::Malformed)?;
    *pos = end;
    Ok(u32::from_le_bytes(
        word.try_into().map_err(|_| Error::Malformed)?,
    ))
}

/// Decode, verify canonical form, and recheck every declaration from an
/// empty environment. No trust in an encoder, cached verdict, or filename.
pub fn verify(input: &[u8]) -> R<Verified> {
    verify_version(input, false)
}

/// Explicitly verify LPCORE02, never reinterpret LPCORE01 as this format.
pub fn verify_v2(input: &[u8]) -> R<Verified> {
    verify_version(input, true)
}

fn verify_version(input: &[u8], extended: bool) -> R<Verified> {
    let (magic, max, width) = if extended {
        (MAGIC_V2, MAX_BYTES_V2, 13)
    } else {
        (MAGIC, MAX_BYTES, 9)
    };
    if input.len() > max {
        return Err(Error::Limit);
    }
    if !input.starts_with(magic) {
        return Err(Error::Malformed);
    }
    let mut pos = magic.len();
    let n = get(input, &mut pos)? as usize;
    let d = get(input, &mut pos)? as usize;
    if n > MAX || d > MAX {
        return Err(Error::Limit);
    }
    if d == 0 || input.len() != 16 + n * width + d * 8 {
        return Err(Error::Malformed);
    }
    let mut nodes = Vec::with_capacity(n);
    for _ in 0..n {
        let tag = input[pos];
        pos += 1;
        let a = get(input, &mut pos)?;
        let b = get(input, &mut pos)?;
        let c = if extended { get(input, &mut pos)? } else { 0 };
        let e = match (tag, b, c) {
            (0, 0, 0) => Expr::Sort(a),
            (1, 0, 0) => Expr::Var(a as usize),
            (2, 0, 0) => Expr::Global(a as usize),
            (3, _, 0) => Expr::Pi(a as usize, b as usize),
            (4, _, 0) => Expr::Lam(a as usize, b as usize),
            (5, _, 0) => Expr::App(a as usize, b as usize),
            (6, _, 0) if extended => Expr::Eq(a as usize, b as usize),
            (7, 0, 0) if extended => Expr::Refl(a as usize),
            (8, _, _) if extended => Expr::Transport(a as usize, b as usize, c as usize),
            _ => return Err(Error::Malformed),
        };
        nodes.push(e);
    }
    let mut definitions = Vec::with_capacity(d);
    for _ in 0..d {
        definitions.push(Definition {
            ty: get(input, &mut pos)? as usize,
            value: get(input, &mut pos)? as usize,
        });
    }
    let (canonical, ds) = normalize(&nodes, &definitions, extended)?;
    if bytes(&canonical, &ds, extended)? != input {
        return Err(Error::NonCanonical);
    }
    let dependencies = audit(&nodes, &definitions, extended)?;
    Ok(Verified {
        nodes,
        definitions,
        dependencies,
        extended,
    })
}
