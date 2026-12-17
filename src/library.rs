//! Versioned modules of dependent declarations with explicit imports and a
//! content lock (#48, phase 1). See docs/library.md.
//!
//! A module lists its imports, a symbol table and declarations over its own
//! node arena. `link` resolves every module against a lock of exact content
//! hashes, rejects cycles, unknown or private references and conflicting
//! copies, flattens the modules in dependency order and runs the dependent
//! kernel and trust audit on the result. Nothing in a module, a lock or a
//! search result is trusted: a linked library exists only after the kernel
//! accepted the flattened environment.
use crate::dependent::{self, Declaration, Definition, Expr};
use crate::trust;
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_MODULES: usize = 256;
pub const MAX_NAME_BYTES: usize = 64;
/// Total nodes over all modules: the kernel's own bound, checked before
/// anything is encoded, hashed or flattened.
pub const MAX_TOTAL_NODES: usize = dependent::MAX_INPUT;
/// Total items over all modules, also the kernel's bound.
pub const MAX_TOTAL_ITEMS: usize = dependent::MAX_INPUT;
/// Total symbol-table entries over all modules.
pub const MAX_TOTAL_SYMBOLS: usize = dependent::MAX_INPUT;
const MAGIC: &[u8; 8] = b"LPMOD001";

/// A reference from a module's `Expr::Global(k)` to a declaration: `k`
/// indexes the module's symbol table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Symbol {
    /// An earlier item of the same module (by position).
    Local(usize),
    /// A public item of a directly imported module, by qualified name.
    Imported { module: String, name: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Item {
    pub name: String,
    pub public: bool,
    /// Node ids are into the module's own `nodes`.
    pub declaration: Declaration,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module {
    pub name: String,
    pub version: u32,
    /// Directly imported module names, strictly ascending.
    pub imports: Vec<String>,
    pub symbols: Vec<Symbol>,
    /// Children point backwards, as for the dependent kernel.
    pub nodes: Vec<Expr>,
    pub items: Vec<Item>,
}

/// One pinned module: name, version and SHA-256 of its canonical encoding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockEntry {
    pub name: String,
    pub version: u32,
    pub hash: [u8; 32],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    /// Structurally invalid module or lock (bad name, unsorted imports,
    /// out-of-range ids, oversized fields).
    Malformed,
    Limit,
    /// The same module name twice with identical content.
    DuplicateModule(String),
    /// The same module name twice with different versions.
    VersionConflict(String),
    /// The same module name and version twice with different content.
    ContentConflict(String),
    /// A selected declaration or resulting checked definition is not a theorem.
    NotTheorem,
    UnknownModule(String),
    Cycle(String),
    /// Two items of one module share a name.
    DuplicateName(String),
    /// A symbol names a module that is not a direct import.
    NotImported(String),
    UnknownName(String),
    Private(String),
    /// A module has no lock entry.
    Unlocked(String),
    /// A lock entry names no supplied module.
    StaleLock(String),
    /// The supplied module's version or hash differs from the lock.
    LockMismatch(String),
    /// The kernel or trust audit rejected the flattened environment.
    Kernel(trust::Error),
    /// A file could not be opened or read.
    Io,
}

/// A qualified name in a linked library.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Name {
    pub module: String,
    pub item: String,
    pub public: bool,
}

/// A kernel-checked library: an immutable snapshot. Its fields are private
/// so the trust report can never describe declarations other than the ones
/// it was computed from; any change means linking again.
///
/// ```compile_fail
/// # fn f(l: &mut lojban_proof::library::Linked) {
/// l.declarations.clear();
/// # }
/// ```
#[derive(Debug)]
pub struct Linked {
    nodes: Vec<Expr>,
    declarations: Vec<Declaration>,
    names: Vec<Name>,
    order: Vec<String>,
    report: trust::Report,
    imports: BTreeMap<String, Vec<String>>,
    lock: Vec<LockEntry>,
}

impl Linked {
    /// The flattened, checked node arena.
    pub fn nodes(&self) -> &[Expr] {
        &self.nodes
    }
    /// Declarations by global ordinal.
    pub fn declarations(&self) -> &[Declaration] {
        &self.declarations
    }
    /// Qualified name and visibility of each global ordinal.
    pub fn names(&self) -> &[Name] {
        &self.names
    }
    /// Module names in link order: every module after its imports.
    pub fn order(&self) -> &[String] {
        &self.order
    }
    /// The exact lock the snapshot was linked against, ascending by name.
    /// A persisted index over this library must record and compare it.
    pub fn lock(&self) -> &[LockEntry] {
        &self.lock
    }
    /// The trust audit of exactly `declarations()`.
    pub fn report(&self) -> &trust::Report {
        &self.report
    }

    /// Global ordinal of `module`'s item `name`, public or not. This is
    /// inspection of the checked snapshot, not import resolution: a module
    /// can only reach public items (see `link`), and a later search must
    /// filter on `Name::public` itself.
    pub fn lookup(&self, module: &str, name: &str) -> Option<usize> {
        self.names
            .iter()
            .position(|n| n.module == module && n.item == name)
    }

    /// Build a structural theorem index over this exact checked snapshot.
    pub fn theorem_index(&self) -> TheoremIndex<'_> {
        TheoremIndex::new(self)
    }

    /// Apply a public theorem by qualified name to explicitly supplied
    /// arguments and check the resulting proof against an independently
    /// supplied closed goal. All expression IDs refer to the separate
    /// caller arena, with Global(k) resolved through public symbols.
    /// No candidate metadata, ordinal or trust claim is accepted.
    pub fn apply_theorem<'a>(
        &'a self,
        theorem: (&str, &str),
        symbols: &[(&str, &str)],
        nodes: &[Expr],
        goal: usize,
        arguments: &[usize],
    ) -> Result<AppliedTheorem<'a>, Error> {
        let offset = self.nodes.len();
        let count = self.declarations.len();
        // One Global node and one App node per argument, one declaration.
        let total = offset
            .checked_add(nodes.len())
            .and_then(|n| n.checked_add(1))
            .and_then(|n| n.checked_add(arguments.len()))
            .ok_or(Error::Limit)?;
        if total > MAX_TOTAL_NODES || count >= MAX_TOTAL_ITEMS {
            return Err(Error::Limit);
        }
        if goal >= nodes.len() || arguments.iter().any(|&id| id >= nodes.len()) {
            return Err(Error::Malformed);
        }
        let ordinal = self.resolve_public(theorem.0, theorem.1)?;
        if self.report.entries()[ordinal].kind != trust::Kind::Theorem {
            return Err(Error::NotTheorem);
        }
        let mut arena = self.external_arena(symbols, nodes)?;
        let mut value = arena.len();
        arena.push(Expr::Global(ordinal));
        for &arg in arguments {
            let next = arena.len();
            arena.push(Expr::App(value, offset + arg));
            value = next;
        }
        let mut declarations = self.declarations.clone();
        declarations.push(Declaration::Definition(Definition {
            ty: offset + goal,
            value,
        }));
        // Audit the exact resulting declaration, including dependencies in
        // the goal and explicit arguments, not just the candidate theorem.
        let report = trust::audit(&arena, &declarations).map_err(|e| match e {
            trust::Error::Limit | trust::Error::Kernel(dependent::Error::Limit) => Error::Limit,
            other => Error::Kernel(other),
        })?;
        if report.entries()[count].kind != trust::Kind::Theorem {
            return Err(Error::NotTheorem);
        }
        Ok(AppliedTheorem {
            library: self,
            theorem: ordinal,
            nodes: arena,
            declarations,
            report,
        })
    }

    /// Search a finite, explicitly supplied argument pool for a checked
    /// application of one public theorem. Try shorter spines first, then
    /// lexicographic order of pool positions, with repetition allowed.
    /// None means only that this finite search space was exhausted.
    pub fn search_theorem_application<'a>(
        &'a self,
        theorem: (&str, &str),
        symbols: &[(&str, &str)],
        nodes: &[Expr],
        goal: usize,
        pool: &[usize],
        options: ApplicationSearchOptions,
    ) -> Result<ApplicationSearch<'a>, Error> {
        if pool.len() > MAX_APPLICATION_POOL
            || options.max_arguments > MAX_APPLICATION_ARGUMENTS
            || options.max_attempts > MAX_APPLICATION_ATTEMPTS
        {
            return Err(Error::Limit);
        }
        if options.max_attempts == 0 || pool.iter().any(|&id| id >= nodes.len()) {
            return Err(Error::Malformed);
        }
        let ordinal = self.resolve_public(theorem.0, theorem.1)?;
        if self.report.entries()[ordinal].kind != trust::Kind::Theorem {
            return Err(Error::NotTheorem);
        }
        // Validate the goal independently even when no argument works.
        self.checked_goal_arena(symbols, nodes, goal)?;
        // Deduplicate IDs without changing the caller's priority order.
        let mut seen = BTreeSet::new();
        let pool: Vec<_> = pool.iter().copied().filter(|id| seen.insert(*id)).collect();
        let mut attempts = 0;
        for arity in 0..=options.max_arguments {
            if arity != 0 && pool.is_empty() {
                break;
            }
            let mut digits = vec![0; arity];
            loop {
                if attempts == options.max_attempts {
                    return Err(Error::Limit);
                }
                attempts += 1;
                let arguments: Vec<_> = digits.iter().map(|&i| pool[i]).collect();
                match self.apply_theorem(theorem, symbols, nodes, goal, &arguments) {
                    Ok(proof) => {
                        return Ok(ApplicationSearch {
                            attempts,
                            arguments,
                            proof: Some(proof),
                        })
                    }
                    // These failures describe this particular argument
                    // spine. A budget error or other failure is not absence.
                    Err(Error::Kernel(trust::Error::Kernel(
                        dependent::Error::Unbound
                        | dependent::Error::ExpectedSort
                        | dependent::Error::ExpectedFunction
                        | dependent::Error::Mismatch,
                    ))) => {}
                    Err(other) => return Err(other),
                }
                // Odometer; no exponentiation or materialized Cartesian product.
                let mut advanced = false;
                for digit in digits.iter_mut().rev() {
                    *digit += 1;
                    if *digit < pool.len() {
                        advanced = true;
                        break;
                    }
                    *digit = 0;
                }
                if !advanced {
                    break;
                }
            }
        }
        Ok(ApplicationSearch {
            attempts,
            arguments: Vec::new(),
            proof: None,
        })
    }

    /// Type-directed variant of finite argument-pool search. Reuses the
    /// checked declaration prefix for lightweight kernel type probes and
    /// prunes ill-typed or non-function prefixes. Each attempted prefix
    /// counts once; pruned descendants do not consume attempts. The
    /// baseline enumeration remains available for comparison.
    pub fn search_theorem_application_pruned<'a>(
        &'a self,
        theorem: (&str, &str),
        symbols: &[(&str, &str)],
        nodes: &[Expr],
        goal: usize,
        pool: &[usize],
        options: ApplicationSearchOptions,
    ) -> Result<ApplicationSearch<'a>, Error> {
        if pool.len() > MAX_APPLICATION_POOL
            || options.max_arguments > MAX_APPLICATION_ARGUMENTS
            || options.max_attempts > MAX_APPLICATION_ATTEMPTS
        {
            return Err(Error::Limit);
        }
        if options.max_attempts == 0 || pool.iter().any(|&id| id >= nodes.len()) {
            return Err(Error::Malformed);
        }
        let ordinal = self.resolve_public(theorem.0, theorem.1)?;
        if self.report.entries()[ordinal].kind != trust::Kind::Theorem {
            return Err(Error::NotTheorem);
        }
        let arena = self.checked_goal_arena(symbols, nodes, goal)?;
        let offset = self.nodes.len();
        let mut seen = BTreeSet::new();
        let choices: Vec<_> = pool
            .iter()
            .copied()
            .filter(|id| seen.insert(*id))
            .map(Some)
            .collect();
        let mut frontier = vec![Vec::new()];
        let mut attempts = 0;
        for depth in 0..=options.max_arguments {
            let mut next = Vec::new();
            let level_choices: &[Option<usize>] = if depth == 0 { &[None] } else { &choices };
            for parent in &frontier {
                for &arg in level_choices {
                    if attempts == options.max_attempts {
                        return Err(Error::Limit);
                    }
                    attempts += 1;
                    let mut arguments = parent.clone();
                    arguments.extend(arg);
                    if arena.len() + 1 + arguments.len() > MAX_TOTAL_NODES {
                        return Err(Error::Limit);
                    }
                    let mut trial = arena.clone();
                    let mut value = trial.len();
                    trial.push(Expr::Global(ordinal));
                    for &id in &arguments {
                        let next = trial.len();
                        trial.push(Expr::App(value, offset + id));
                        value = next;
                    }
                    let probe = dependent::probe_application(
                        &trial,
                        &self.declarations,
                        offset + goal,
                        value,
                        depth < options.max_arguments && !choices.is_empty(),
                    )
                    .map_err(|e| match e {
                        dependent::Error::Limit => Error::Limit,
                        other => Error::Kernel(trust::Error::Kernel(other)),
                    })?;
                    match probe {
                        dependent::ApplicationProbe::Match => {
                            // A probe cannot authorize a proof. Rebuild and
                            // independently run the full existing audit.
                            let proof =
                                self.apply_theorem(theorem, symbols, nodes, goal, &arguments)?;
                            return Ok(ApplicationSearch {
                                attempts,
                                arguments,
                                proof: Some(proof),
                            });
                        }
                        dependent::ApplicationProbe::Extend => next.push(arguments),
                        dependent::ApplicationProbe::Dead => {}
                    }
                }
            }
            if next.is_empty() {
                break;
            }
            frontier = next;
        }
        Ok(ApplicationSearch {
            attempts,
            arguments: Vec::new(),
            proof: None,
        })
    }

    fn checked_goal_arena(
        &self,
        symbols: &[(&str, &str)],
        nodes: &[Expr],
        root: usize,
    ) -> Result<Vec<Expr>, Error> {
        let offset = self.nodes.len();
        if symbols.len() > MAX_TOTAL_SYMBOLS
            || nodes.len() >= MAX_TOTAL_NODES - offset
            || self.declarations.len() >= MAX_TOTAL_ITEMS
        {
            return Err(Error::Limit);
        }
        if root >= nodes.len() {
            return Err(Error::Malformed);
        }
        let mut arena = self.external_arena(symbols, nodes)?;
        let prop = arena.len();
        arena.push(Expr::Sort(0));
        let mut declarations = self.declarations.clone();
        declarations.push(Declaration::Definition(Definition {
            ty: prop,
            value: root + offset,
        }));
        dependent::check_declarations(&arena, &declarations).map_err(|e| {
            if e == dependent::Error::Limit {
                Error::Limit
            } else {
                Error::Kernel(trust::Error::Kernel(e))
            }
        })?;
        arena.pop();
        Ok(arena)
    }

    fn resolve_public(&self, module: &str, item: &str) -> Result<usize, Error> {
        if !valid_name(module) || !valid_name(item) {
            return Err(Error::Malformed);
        }
        let ordinal = self
            .lookup(module, item)
            .ok_or_else(|| Error::UnknownName(format!("{module}.{item}")))?;
        if !self.names[ordinal].public {
            return Err(Error::Private(format!("{module}.{item}")));
        }
        Ok(ordinal)
    }

    // Caller reserves any additional generated nodes and declarations.
    fn external_arena(&self, symbols: &[(&str, &str)], nodes: &[Expr]) -> Result<Vec<Expr>, Error> {
        let offset = self.nodes.len();
        if symbols.len() > MAX_TOTAL_SYMBOLS || nodes.len() > MAX_TOTAL_NODES - offset {
            return Err(Error::Limit);
        }
        let mut globals = Vec::with_capacity(symbols.len());
        for &(module, item) in symbols {
            globals.push(self.resolve_public(module, item)?);
        }
        let mut arena = self.nodes.clone();
        for (id, node) in nodes.iter().enumerate() {
            arena.push(match *node {
                Expr::Global(k) => Expr::Global(*globals.get(k).ok_or(Error::Malformed)?),
                Expr::Pi(a, b) if a < id && b < id => Expr::Pi(a + offset, b + offset),
                Expr::Lam(a, b) if a < id && b < id => Expr::Lam(a + offset, b + offset),
                Expr::App(a, b) if a < id && b < id => Expr::App(a + offset, b + offset),
                Expr::Eq(..) | Expr::Refl(_) | Expr::Transport(..) => return Err(Error::Malformed),
                Expr::Pi(_, _) | Expr::Lam(_, _) | Expr::App(_, _) => {
                    return Err(Error::Malformed);
                }
                leaf => leaf,
            });
        }
        Ok(arena)
    }

    /// Compare two independently linked snapshots by their pinned module
    /// identities, then propagate changes through each snapshot's own DAG.
    /// This is a conservative module-level invalidation plan, not a proof
    /// that unaffected ordinals or cached certificates can be reused.
    pub fn change_impact<'a>(&'a self, next: &'a Linked) -> ChangeImpact<'a> {
        let old: BTreeMap<_, _> = self.lock.iter().map(|e| (e.name.as_str(), e)).collect();
        let new: BTreeMap<_, _> = next.lock.iter().map(|e| (e.name.as_str(), e)).collect();
        let mut added = Vec::new();
        let mut removed = Vec::new();
        let mut changed = Vec::new();
        for (&name, entry) in &old {
            match new.get(name) {
                None => removed.push(name.to_owned()),
                Some(other) if entry != other => changed.push(name.to_owned()),
                Some(_) => {}
            }
        }
        for &name in new.keys() {
            if !old.contains_key(name) {
                added.push(name.to_owned());
            }
        }
        let old_roots = removed.iter().chain(&changed).map(String::as_str).collect();
        let new_roots = added.iter().chain(&changed).map(String::as_str).collect();
        let invalidate = self.affected_modules(&old_roots);
        let recheck = next.affected_modules(&new_roots);
        ChangeImpact {
            old_lock: self.lock(),
            new_lock: next.lock(),
            added,
            removed,
            changed,
            invalidate,
            recheck,
        }
    }

    fn affected_modules(&self, roots: &BTreeSet<&str>) -> Vec<String> {
        let mut affected = BTreeSet::new();
        let mut ordered = Vec::new();
        // The checked order is topological; every imported module has
        // already been visited, so one forward pass propagates all roots.
        for module in &self.order {
            if roots.contains(module.as_str())
                || self.imports[module]
                    .iter()
                    .any(|dependency| affected.contains(dependency.as_str()))
            {
                affected.insert(module.as_str());
                ordered.push(module.clone());
            }
        }
        ordered
    }

    /// Modules that import `module` directly or transitively, ascending.
    /// These must be relinked when `module` changes.
    pub fn dependents(&self, module: &str) -> Vec<String> {
        let mut found = BTreeSet::new();
        let mut stack = vec![module.to_owned()];
        while let Some(m) = stack.pop() {
            for (importer, list) in &self.imports {
                if list.contains(&m) && found.insert(importer.clone()) {
                    stack.push(importer.clone());
                }
            }
        }
        found.into_iter().collect()
    }
}

/// Hard limits on finite argument-pool search, in addition to kernel bounds.
pub const MAX_APPLICATION_POOL: usize = 32;
pub const MAX_APPLICATION_ARGUMENTS: usize = 4;
pub const MAX_APPLICATION_ATTEMPTS: usize = 128;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ApplicationSearchOptions {
    /// Maximum number of arguments per spine (zero permits direct reuse).
    pub max_arguments: usize,
    /// Positive cap on attempted spines, including the zero-argument case.
    pub max_attempts: usize,
}

#[derive(Debug)]
pub struct ApplicationSearch<'a> {
    attempts: usize,
    arguments: Vec<usize>,
    proof: Option<AppliedTheorem<'a>>,
}

impl<'a> ApplicationSearch<'a> {
    pub fn attempts(&self) -> usize {
        self.attempts
    }

    /// The chosen caller-arena IDs, only when a checked proof was found.
    pub fn arguments(&self) -> Option<&[usize]> {
        self.proof.as_ref().map(|_| self.arguments.as_slice())
    }

    pub fn proof(&self) -> Option<&AppliedTheorem<'a>> {
        self.proof.as_ref()
    }
}

/// A checked theorem application in an extended, immutable environment.
/// The last declaration is the resulting theorem; all earlier declarations
/// and their names belong to the original snapshot. This is not a new
/// linked module or authorization to import or persist the declaration.
#[derive(Debug)]
pub struct AppliedTheorem<'a> {
    library: &'a Linked,
    theorem: usize,
    nodes: Vec<Expr>,
    declarations: Vec<Declaration>,
    report: trust::Report,
}

impl<'a> AppliedTheorem<'a> {
    pub fn library(&self) -> &'a Linked {
        self.library
    }

    pub fn theorem(&self) -> &'a Name {
        &self.library.names[self.theorem]
    }

    pub fn nodes(&self) -> &[Expr] {
        &self.nodes
    }

    pub fn declarations(&self) -> &[Declaration] {
        &self.declarations
    }

    pub fn report(&self) -> &trust::Report {
        &self.report
    }

    pub fn ordinal(&self) -> usize {
        self.declarations.len() - 1
    }
}

/// Module-level change impact between two checked, immutable snapshots.
/// The direct change lists are ascending by name. Each impact list is in
/// the corresponding snapshot's dependency-first link order, with no
/// duplicates. Locks identify the exact compared content, not its origin.
#[derive(Debug, PartialEq, Eq)]
pub struct ChangeImpact<'a> {
    pub old_lock: &'a [LockEntry],
    pub new_lock: &'a [LockEntry],
    pub added: Vec<String>,
    pub removed: Vec<String>,
    /// Existing modules with a different pinned version or content hash.
    pub changed: Vec<String>,
    /// Old changed/removed modules and their transitive importers.
    pub invalidate: Vec<String>,
    /// New changed/added modules and their transitive importers.
    pub recheck: Vec<String>,
}

/// A public, checked theorem suggested by an index. The trust entry is
/// from the same snapshot, including all transitive postulate dependencies.
/// A candidate is not a proof of a new goal or an authorization to import.
#[derive(Debug, PartialEq, Eq)]
pub struct TheoremCandidate<'a> {
    pub ordinal: usize,
    pub name: &'a Name,
    pub trust: &'a trust::Entry,
}

// Child classes, not original node IDs, identify a structural expression.
// Global ordinals and de Bruijn indices are deliberately not renamed.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Shape {
    Sort(u32),
    Var(usize),
    Global(usize),
    Pi(usize, usize),
    Lam(usize, usize),
    App(usize, usize),
    Eq(usize, usize),
    Refl(usize),
    Transport(usize, usize, usize),
}

/// Exact structural type search within one linked environment. Borrowing the
/// snapshot prevents the index from outliving it. There is no serialized
/// index or cross-environment ordinal matching, beta/delta conversion or
/// unification. Query and candidate ordinals are local to this snapshot.
#[derive(Debug)]
pub struct TheoremIndex<'a> {
    library: &'a Linked,
    classes: Vec<usize>,
    intern: BTreeMap<Shape, usize>,
    by_type: BTreeMap<usize, Vec<usize>>,
}

impl<'a> TheoremIndex<'a> {
    fn new(library: &'a Linked) -> Self {
        let mut intern = BTreeMap::new();
        let mut classes = Vec::with_capacity(library.nodes().len());
        // Link and the kernel enforce backward edges. Intern bottom-up
        // without recursively expanding shared subexpressions.
        for node in library.nodes() {
            let key = match *node {
                Expr::Sort(n) => Shape::Sort(n),
                Expr::Var(n) => Shape::Var(n),
                Expr::Global(n) => Shape::Global(n),
                Expr::Pi(a, b) => Shape::Pi(classes[a], classes[b]),
                Expr::Lam(a, b) => Shape::Lam(classes[a], classes[b]),
                Expr::App(a, b) => Shape::App(classes[a], classes[b]),
                Expr::Eq(a, b) => Shape::Eq(classes[a], classes[b]),
                Expr::Refl(a) => Shape::Refl(classes[a]),
                Expr::Transport(m, b, p) => Shape::Transport(classes[m], classes[b], classes[p]),
            };
            let class = *intern.entry(key).or_insert(classes.len());
            classes.push(class);
        }
        let mut by_type: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (ordinal, declaration) in library.declarations().iter().enumerate() {
            if library.names()[ordinal].public
                && library.report().entries()[ordinal].kind == trust::Kind::Theorem
            {
                by_type
                    .entry(classes[declaration.ty()])
                    .or_default()
                    .push(ordinal);
            }
        }
        Self {
            library,
            classes,
            intern,
            by_type,
        }
    }

    /// The lock to which all returned ordinals and trust entries belong.
    pub fn lock(&self) -> &'a [LockEntry] {
        self.library.lock()
    }

    fn candidate(&self, ordinal: usize) -> TheoremCandidate<'a> {
        TheoremCandidate {
            ordinal,
            name: &self.library.names()[ordinal],
            trust: &self.library.report().entries()[ordinal],
        }
    }

    /// Find a public theorem by its exact qualified name. Postulates,
    /// non-theorem definitions, private items and missing names are absent.
    pub fn find_theorem(&self, module: &str, item: &str) -> Option<TheoremCandidate<'a>> {
        let ordinal = self.library.lookup(module, item)?;
        (self.library.names()[ordinal].public
            && self.library.report().entries()[ordinal].kind == trust::Kind::Theorem)
            .then(|| self.candidate(ordinal))
    }

    /// Match a declaration's type against public theorems, in link order.
    /// The query may be any checked declaration, including a postulate or
    /// private declaration; the result never contains either. A different
    /// type with the same normal form need not match.
    pub fn matching_theorems(
        &self,
        declaration: usize,
    ) -> Result<Vec<TheoremCandidate<'a>>, Error> {
        let declaration = self
            .library
            .declarations()
            .get(declaration)
            .ok_or(Error::Malformed)?;
        Ok(self
            .by_type
            .get(&self.classes[declaration.ty()])
            .into_iter()
            .flatten()
            .map(|&ordinal| self.candidate(ordinal))
            .collect())
    }

    /// Search for public theorems of a new proposition, expressed in a
    /// separate backward-edge arena. Global(k) names symbols[k], a
    /// (module, item) pair resolved in this snapshot, never a raw ordinal.
    /// Only public globals may be named. The kernel checks the proposition
    /// in the linked environment before searching. No proof is generated,
    /// no module import is authorized, and no new declaration is retained.
    pub fn matching_goal(
        &self,
        symbols: &[(&str, &str)],
        nodes: &[Expr],
        root: usize,
    ) -> Result<Vec<TheoremCandidate<'a>>, Error> {
        let offset = self.library.nodes().len();
        let arena = self.library.checked_goal_arena(symbols, nodes, root)?;
        // A new structural class cannot match a library class, nor can
        // any expression containing it. No recursive expansion or new
        // interning is necessary for the query.
        let mut classes: Vec<Option<usize>> = Vec::with_capacity(nodes.len());
        for node in &arena[offset..] {
            let pair = |a: usize, b: usize, make: fn(usize, usize) -> Shape| {
                Some(make(classes[a - offset]?, classes[b - offset]?))
            };
            let key = match *node {
                Expr::Sort(n) => Some(Shape::Sort(n)),
                Expr::Var(n) => Some(Shape::Var(n)),
                Expr::Global(n) => Some(Shape::Global(n)),
                Expr::Pi(a, b) => pair(a, b, Shape::Pi),
                Expr::Lam(a, b) => pair(a, b, Shape::Lam),
                Expr::App(a, b) => pair(a, b, Shape::App),
                Expr::Eq(a, b) => pair(a, b, Shape::Eq),
                Expr::Refl(a) => classes[a - offset].map(Shape::Refl),
                Expr::Transport(m, b, p) => classes[m - offset]
                    .zip(classes[b - offset])
                    .zip(classes[p - offset])
                    .map(|((m, b), p)| Shape::Transport(m, b, p)),
            };
            classes.push(key.and_then(|k| self.intern.get(&k).copied()));
        }
        Ok(classes[root]
            .and_then(|class| self.by_type.get(&class))
            .into_iter()
            .flatten()
            .map(|&ordinal| self.candidate(ordinal))
            .collect())
    }
}

fn valid_name(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= MAX_NAME_BYTES
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'\'' | b'-'))
}

fn put_u32(out: &mut Vec<u8>, n: usize) -> Result<(), Error> {
    let n = u32::try_from(n).map_err(|_| Error::Limit)?;
    out.extend_from_slice(&n.to_le_bytes());
    Ok(())
}

fn put_str(out: &mut Vec<u8>, s: &str) -> Result<(), Error> {
    if !valid_name(s) {
        return Err(Error::Malformed);
    }
    put_u32(out, s.len())?;
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

/// Canonical, injective encoding of a module. Its SHA-256 is the lock hash.
/// Rejects modules that are not well formed, so two encodings never stand
/// for one module.
pub fn encode(m: &Module) -> Result<Vec<u8>, Error> {
    if m.imports.len() > MAX_MODULES
        || m.nodes.len() > MAX_TOTAL_NODES
        || m.items.len() > MAX_TOTAL_ITEMS
        || m.symbols.len() > MAX_TOTAL_SYMBOLS
    {
        return Err(Error::Limit);
    }
    // Validate names before comparing them.
    if !valid_name(&m.name) || m.imports.iter().any(|i| !valid_name(i)) {
        return Err(Error::Malformed);
    }
    if m.imports.windows(2).any(|w| w[0] >= w[1]) || m.imports.contains(&m.name) {
        return Err(Error::Malformed);
    }
    let mut out = MAGIC.to_vec();
    put_str(&mut out, &m.name)?;
    out.extend_from_slice(&m.version.to_le_bytes());
    put_u32(&mut out, m.imports.len())?;
    for i in &m.imports {
        put_str(&mut out, i)?;
    }
    put_u32(&mut out, m.symbols.len())?;
    for s in &m.symbols {
        match s {
            Symbol::Local(i) => {
                if *i >= m.items.len() {
                    return Err(Error::Malformed);
                }
                out.push(0);
                put_u32(&mut out, *i)?;
            }
            Symbol::Imported { module, name } => {
                out.push(1);
                put_str(&mut out, module)?;
                put_str(&mut out, name)?;
            }
        }
    }
    put_u32(&mut out, m.nodes.len())?;
    for (id, node) in m.nodes.iter().enumerate() {
        let (tag, a, b) = match *node {
            Expr::Sort(l) => (0, l as usize, None),
            Expr::Var(i) => (1, i, None),
            Expr::Global(k) if k < m.symbols.len() => (2, k, None),
            Expr::Pi(x, y) => (3, x, Some(y)),
            Expr::Lam(x, y) => (4, x, Some(y)),
            Expr::App(x, y) => (5, x, Some(y)),
            Expr::Global(_) | Expr::Eq(..) | Expr::Refl(_) | Expr::Transport(..) => {
                return Err(Error::Malformed)
            }
        };
        if tag >= 3 && (a >= id || b.is_some_and(|b| b >= id)) {
            return Err(Error::Malformed);
        }
        out.push(tag);
        put_u32(&mut out, a)?;
        if let Some(b) = b {
            put_u32(&mut out, b)?;
        }
    }
    put_u32(&mut out, m.items.len())?;
    for item in &m.items {
        put_str(&mut out, &item.name)?;
        out.push(u8::from(item.public));
        let ids = match item.declaration {
            Declaration::Postulate { ty } => {
                out.push(0);
                vec![ty]
            }
            Declaration::Definition(Definition { ty, value }) => {
                out.push(1);
                vec![ty, value]
            }
        };
        for id in ids {
            if id >= m.nodes.len() {
                return Err(Error::Malformed);
            }
            put_u32(&mut out, id)?;
        }
    }
    Ok(out)
}

/// Bounded reader over untrusted bytes: every length is checked against
/// the remaining input and the format's limits before anything is
/// allocated or compared.
struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn take(&mut self, n: usize) -> Result<&[u8], Error> {
        let end = self.at.checked_add(n).ok_or(Error::Malformed)?;
        let out = self.bytes.get(self.at..end).ok_or(Error::Malformed)?;
        self.at = end;
        Ok(out)
    }
    fn u8(&mut self) -> Result<u8, Error> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<u32, Error> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }
    /// A count, rejected as `Limit` above `max`, and as `Malformed` when
    /// the remaining input cannot hold `n` records of at least `min_record`
    /// bytes, both before any allocation.
    fn count(&mut self, max: usize, min_record: usize) -> Result<usize, Error> {
        let n = self.u32()? as usize;
        if n > max {
            return Err(Error::Limit);
        }
        if n.saturating_mul(min_record) > self.bytes.len() - self.at {
            return Err(Error::Malformed);
        }
        Ok(n)
    }
    fn name(&mut self) -> Result<String, Error> {
        let n = self.u32()? as usize;
        if n == 0 || n > MAX_NAME_BYTES {
            return Err(Error::Malformed);
        }
        let s = std::str::from_utf8(self.take(n)?).map_err(|_| Error::Malformed)?;
        if !valid_name(s) {
            return Err(Error::Malformed);
        }
        Ok(s.to_owned())
    }
    fn finish(&self) -> Result<(), Error> {
        if self.at == self.bytes.len() {
            Ok(())
        } else {
            Err(Error::Malformed)
        }
    }
}

/// Smallest encoded name: a u32 length and one byte.
const MIN_NAME: usize = 5;

/// Upper bound on an encoded module, in bytes (935,008). Conservative:
/// node 0 cannot have two children, so the largest attainable module is
/// four bytes shorter. Every module `encode`
/// accepts fits: the largest name, imports, symbols, nodes and items.
pub const MAX_MODULE_BYTES: usize = 8
    + (4 + MAX_NAME_BYTES)
    + 4
    + 4
    + MAX_MODULES * (4 + MAX_NAME_BYTES)
    + 4
    + MAX_TOTAL_SYMBOLS * (1 + 2 * (4 + MAX_NAME_BYTES))
    + 4
    + MAX_TOTAL_NODES * 9
    + 4
    + MAX_TOTAL_ITEMS * (4 + MAX_NAME_BYTES + 2 + 8);

/// Parse an untrusted module encoding. The result re-encodes to exactly
/// the input, so a module has one accepted byte form and its lock hash is
/// the hash of the bytes read.
pub fn decode(bytes: &[u8]) -> Result<Module, Error> {
    if bytes.len() > MAX_MODULE_BYTES {
        return Err(Error::Limit);
    }
    let mut r = Reader { bytes, at: 0 };
    if r.take(8)? != MAGIC {
        return Err(Error::Malformed);
    }
    let name = r.name()?;
    let version = r.u32()?;
    let n = r.count(MAX_MODULES, MIN_NAME)?;
    let imports = (0..n).map(|_| r.name()).collect::<Result<Vec<_>, _>>()?;
    let n = r.count(MAX_TOTAL_SYMBOLS, 5)?;
    let mut symbols = Vec::with_capacity(n);
    for _ in 0..n {
        symbols.push(match r.u8()? {
            0 => Symbol::Local(r.u32()? as usize),
            1 => Symbol::Imported {
                module: r.name()?,
                name: r.name()?,
            },
            _ => return Err(Error::Malformed),
        });
    }
    let n = r.count(MAX_TOTAL_NODES, 5)?;
    let mut nodes = Vec::with_capacity(n);
    for _ in 0..n {
        let tag = r.u8()?;
        let a = r.u32()? as usize;
        nodes.push(match tag {
            0 => Expr::Sort(a as u32),
            1 => Expr::Var(a),
            2 => Expr::Global(a),
            3 => Expr::Pi(a, r.u32()? as usize),
            4 => Expr::Lam(a, r.u32()? as usize),
            5 => Expr::App(a, r.u32()? as usize),
            _ => return Err(Error::Malformed),
        });
    }
    let n = r.count(MAX_TOTAL_ITEMS, MIN_NAME + 2 + 4)?;
    let mut items = Vec::with_capacity(n);
    for _ in 0..n {
        let name = r.name()?;
        let public = match r.u8()? {
            0 => false,
            1 => true,
            _ => return Err(Error::Malformed),
        };
        let declaration = match r.u8()? {
            0 => Declaration::Postulate {
                ty: r.u32()? as usize,
            },
            1 => Declaration::Definition(Definition {
                ty: r.u32()? as usize,
                value: r.u32()? as usize,
            }),
            _ => return Err(Error::Malformed),
        };
        items.push(Item {
            name,
            public,
            declaration,
        });
    }
    r.finish()?;
    let module = Module {
        name,
        version,
        imports,
        symbols,
        nodes,
        items,
    };
    // Structural checks (ids, order, back references) live in `encode`;
    // requiring the exact bytes back also rules out any second form.
    if encode(&module)? != bytes {
        return Err(Error::Malformed);
    }
    Ok(module)
}

const LOCK_MAGIC: &[u8; 8] = b"LPLOCK01";
/// Longest accepted lock file, in bytes (26,636).
pub const MAX_LOCK_BYTES: usize = 8 + 4 + MAX_MODULES * (4 + MAX_NAME_BYTES + 4 + 32);

/// Canonical lock file: entries strictly ascending by name.
pub fn encode_lock(lock: &[LockEntry]) -> Result<Vec<u8>, Error> {
    if lock.len() > MAX_MODULES {
        return Err(Error::Limit);
    }
    if lock.iter().any(|e| !valid_name(&e.name)) || lock.windows(2).any(|w| w[0].name >= w[1].name)
    {
        return Err(Error::Malformed);
    }
    let mut out = LOCK_MAGIC.to_vec();
    put_u32(&mut out, lock.len())?;
    for e in lock {
        put_str(&mut out, &e.name)?;
        out.extend_from_slice(&e.version.to_le_bytes());
        out.extend_from_slice(&e.hash);
    }
    Ok(out)
}

/// Parse an untrusted lock file; it must be canonical.
pub fn decode_lock(bytes: &[u8]) -> Result<Vec<LockEntry>, Error> {
    if bytes.len() > MAX_LOCK_BYTES {
        return Err(Error::Limit);
    }
    let mut r = Reader { bytes, at: 0 };
    if r.take(8)? != LOCK_MAGIC {
        return Err(Error::Malformed);
    }
    let n = r.count(MAX_MODULES, MIN_NAME + 4 + 32)?;
    let mut lock = Vec::with_capacity(n);
    for _ in 0..n {
        let name = r.name()?;
        let version = r.u32()?;
        let mut hash = [0u8; 32];
        hash.copy_from_slice(r.take(32)?);
        lock.push(LockEntry {
            name,
            version,
            hash,
        });
    }
    r.finish()?;
    if encode_lock(&lock)? != bytes {
        return Err(Error::Malformed);
    }
    Ok(lock)
}

/// Decode modules and a lock from untrusted bytes and link them. Each
/// module's hash is taken over the bytes as read.
pub fn link_bytes(modules: &[&[u8]], lock: &[u8]) -> Result<Linked, Error> {
    if modules.len() > MAX_MODULES {
        return Err(Error::Limit);
    }
    let lock = decode_lock(lock)?;
    // Stop at the first module past the aggregate budgets, so at most one
    // module's worth of decoding happens beyond what `link` would accept.
    let mut totals = Totals::default();
    let mut decoded = Vec::with_capacity(modules.len());
    for bytes in modules {
        let m = decode(bytes)?;
        totals.add(&m)?;
        decoded.push(m);
    }
    link(&decoded, &lock)
}

/// Read at most `cap` bytes from `path`. One byte more is attempted, so a
/// longer file is `Limit` rather than silently truncated to a prefix that
/// might itself decode. An unreadable path is `Io`. A cap that cannot be
/// extended by one byte (`usize::MAX` on 64-bit targets) is `Limit`.
///
/// The cap bounds bytes, not time: a FIFO or device can block. Pass only
/// trusted regular-file paths, or enforce an I/O policy separately.
pub fn read_bounded(path: &std::path::Path, cap: usize) -> Result<Vec<u8>, Error> {
    use std::io::Read;
    // Checked before the file is opened: a cap with no room for the extra
    // byte would otherwise wrap to take(0) and read nothing.
    let limit = u64::try_from(cap)
        .ok()
        .and_then(|c| c.checked_add(1))
        .ok_or(Error::Limit)?;
    let file = std::fs::File::open(path).map_err(|_| Error::Io)?;
    let mut bytes = Vec::new();
    file.take(limit)
        .read_to_end(&mut bytes)
        .map_err(|_| Error::Io)?;
    if bytes.len() > cap {
        return Err(Error::Limit);
    }
    Ok(bytes)
}

/// Read module files and a lock file with bounded reads, then
/// `link_bytes`. Paths are taken as given; nothing is resolved relative to
/// a module's content.
pub fn link_files(modules: &[&std::path::Path], lock: &std::path::Path) -> Result<Linked, Error> {
    if modules.len() > MAX_MODULES {
        return Err(Error::Limit);
    }
    let lock = decode_lock(&read_bounded(lock, MAX_LOCK_BYTES)?)?;
    // Decode each file as it is read, with the same aggregate accounting
    // as `link_bytes`, so at most one file beyond the budgets is held.
    let mut totals = Totals::default();
    let mut decoded = Vec::with_capacity(modules.len());
    for path in modules {
        let m = decode(&read_bounded(path, MAX_MODULE_BYTES)?)?;
        totals.add(&m)?;
        decoded.push(m);
    }
    link(&decoded, &lock)
}

#[derive(Default)]
struct Totals {
    nodes: usize,
    items: usize,
    symbols: usize,
}

impl Totals {
    fn add(&mut self, m: &Module) -> Result<(), Error> {
        self.nodes += m.nodes.len();
        self.items += m.items.len();
        self.symbols += m.symbols.len();
        if self.nodes > MAX_TOTAL_NODES
            || self.items > MAX_TOTAL_ITEMS
            || self.symbols > MAX_TOTAL_SYMBOLS
        {
            return Err(Error::Limit);
        }
        Ok(())
    }
}

/// The lock entry for a module as supplied. Producing a lock is not a
/// review of its content; `link` still checks everything.
pub fn lock_entry(m: &Module) -> Result<LockEntry, Error> {
    // Encoding validates the name before anything is copied.
    let hash = sha256(&encode(m)?);
    Ok(LockEntry {
        name: m.name.clone(),
        version: m.version,
        hash,
    })
}

/// Resolve, flatten and kernel-check `modules` against `lock`. The lock
/// must pin exactly the supplied modules, ascending by name.
pub fn link(modules: &[Module], lock: &[LockEntry]) -> Result<Linked, Error> {
    if modules.len() > MAX_MODULES || lock.len() > MAX_MODULES {
        return Err(Error::Limit);
    }
    // Aggregate budgets first, so no module is encoded, hashed or copied
    // beyond what the kernel could ever accept.
    let (mut nodes_total, mut items_total, mut symbols_total) = (0usize, 0usize, 0usize);
    for m in modules {
        if m.imports.len() > MAX_MODULES {
            return Err(Error::Limit);
        }
        let add = |total: usize, n: usize| total.checked_add(n).ok_or(Error::Limit);
        nodes_total = add(nodes_total, m.nodes.len())?;
        items_total = add(items_total, m.items.len())?;
        symbols_total = add(symbols_total, m.symbols.len())?;
        if nodes_total > MAX_TOTAL_NODES
            || items_total > MAX_TOTAL_ITEMS
            || symbols_total > MAX_TOTAL_SYMBOLS
        {
            return Err(Error::Limit);
        }
    }
    // Names are validated before they are compared or copied.
    if lock.iter().any(|e| !valid_name(&e.name)) || lock.windows(2).any(|w| w[0].name >= w[1].name)
    {
        return Err(Error::Malformed);
    }
    let mut by_name: BTreeMap<&str, (&Module, Vec<u8>)> = BTreeMap::new();
    for m in modules {
        let bytes = encode(m)?;
        if let Some((other, other_bytes)) = by_name.get(m.name.as_str()) {
            let name = m.name.clone();
            return Err(if other.version != m.version {
                Error::VersionConflict(name)
            } else if *other_bytes != bytes {
                Error::ContentConflict(name)
            } else {
                Error::DuplicateModule(name)
            });
        }
        by_name.insert(&m.name, (m, bytes));
    }
    for e in lock {
        if !by_name.contains_key(e.name.as_str()) {
            return Err(Error::StaleLock(e.name.clone()));
        }
    }
    for (name, (m, bytes)) in &by_name {
        let entry = lock
            .iter()
            .find(|e| e.name == *name)
            .ok_or_else(|| Error::Unlocked((*name).to_owned()))?;
        if entry.version != m.version || entry.hash != sha256(bytes) {
            return Err(Error::LockMismatch((*name).to_owned()));
        }
        for i in &m.imports {
            if !by_name.contains_key(i.as_str()) {
                return Err(Error::UnknownModule(i.clone()));
            }
        }
        let mut seen = BTreeSet::new();
        for item in &m.items {
            if !seen.insert(item.name.as_str()) {
                return Err(Error::DuplicateName(format!("{name}.{}", item.name)));
            }
        }
    }
    // Depth-first topological order, visiting names in ascending order so
    // the result does not depend on the order modules were supplied in.
    let mut order: Vec<&str> = Vec::new();
    let mut state: BTreeMap<&str, bool> = BTreeMap::new(); // false: on stack
    for &start in by_name.keys() {
        if state.contains_key(start) {
            continue;
        }
        let mut stack = vec![(start, 0usize)];
        state.insert(start, false);
        while let Some((name, next)) = stack.pop() {
            let imports = &by_name[name].0.imports;
            if let Some(dep) = imports.get(next) {
                stack.push((name, next + 1));
                match state.get(dep.as_str()) {
                    Some(false) => return Err(Error::Cycle(dep.clone())),
                    Some(true) => {}
                    None => {
                        state.insert(dep, false);
                        stack.push((dep, 0));
                    }
                }
            } else {
                state.insert(name, true);
                order.push(name);
            }
        }
    }
    let mut nodes = Vec::new();
    let mut declarations = Vec::new();
    let mut names: Vec<Name> = Vec::new();
    let mut ordinals: BTreeMap<(&str, &str), (usize, bool)> = BTreeMap::new();
    for &name in &order {
        let m = by_name[name].0;
        let first = declarations.len();
        let mut table = Vec::with_capacity(m.symbols.len());
        for s in &m.symbols {
            table.push(match s {
                Symbol::Local(i) => first + i,
                Symbol::Imported { module, name: item } => {
                    let q = format!("{module}.{item}");
                    if !m.imports.contains(module) {
                        return Err(Error::NotImported(q));
                    }
                    match ordinals.get(&(module.as_str(), item.as_str())) {
                        None => return Err(Error::UnknownName(q)),
                        Some((_, false)) => return Err(Error::Private(q)),
                        Some((g, true)) => *g,
                    }
                }
            });
        }
        let offset = nodes.len();
        for node in &m.nodes {
            nodes.push(match *node {
                Expr::Global(k) => Expr::Global(table[k]),
                Expr::Pi(a, b) => Expr::Pi(a + offset, b + offset),
                Expr::Lam(a, b) => Expr::Lam(a + offset, b + offset),
                Expr::App(a, b) => Expr::App(a + offset, b + offset),
                Expr::Eq(..) | Expr::Refl(_) | Expr::Transport(..) => return Err(Error::Malformed),
                leaf => leaf,
            });
        }
        for item in &m.items {
            declarations.push(match item.declaration {
                Declaration::Postulate { ty } => Declaration::Postulate { ty: ty + offset },
                Declaration::Definition(d) => Declaration::Definition(Definition {
                    ty: d.ty + offset,
                    value: d.value + offset,
                }),
            });
            ordinals.insert((name, item.name.as_str()), (names.len(), item.public));
            names.push(Name {
                module: name.to_owned(),
                item: item.name.clone(),
                public: item.public,
            });
        }
    }
    // A Local symbol to a later item, or to the item itself, becomes a
    // forward global reference and is rejected here by the kernel.
    let report = trust::audit(&nodes, &declarations).map_err(Error::Kernel)?;
    let imports = by_name
        .iter()
        .map(|(n, (m, _))| ((*n).to_owned(), m.imports.clone()))
        .collect();
    Ok(Linked {
        nodes,
        declarations,
        names,
        order: order.into_iter().map(str::to_owned).collect(),
        report,
        imports,
        lock: lock.to_vec(),
    })
}

/// SHA-256 (FIPS 180-4).
pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&((data.len() as u64).wrapping_mul(8)).to_be_bytes());
    for block in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, word) in block.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *x = x.wrapping_add(y);
        }
    }
    let mut out = [0u8; 32];
    for (chunk, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(h) {
        chunk.copy_from_slice(&word.to_be_bytes());
    }
    out
}
