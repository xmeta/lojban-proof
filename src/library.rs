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
            Expr::Global(_) => return Err(Error::Malformed),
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
