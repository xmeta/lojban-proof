# Versioned modules and dependency lock (#48, phase 1)

`src/library.rs` adds modules of dependent declarations with explicit
imports, public/private items and a content lock. It is a resolution and
integrity layer over the existing dependent kernel and trust audit
([dependent core](dependent-core.md)); it adds no logic of its own.

## Model

- A `Module` has a name, a `version`, its direct `imports` (strictly
  ascending, never itself), a symbol table, its own node arena and
  `items`. Each item is a postulate or a definition, public or private.
- `Expr::Global(k)` inside a module means symbol `k`: either
  `Local(i)`, an item of the same module, or `Imported { module, name }`,
  a qualified reference to an item of a direct import. References are
  always qualified, so there is no ambiguous or implicit import.
- Names are 1–64 bytes of ASCII letters, digits and `_ . ' -`.

## Canonical encoding and lock

`encode` produces the canonical bytes (`LPMOD001`, then name, version,
imports, symbols, nodes and items, with u32 little-endian lengths). It
rejects any module that is not well formed (bad names, unsorted imports,
out-of-range symbol, node or item ids, forward node references), so one
module has exactly one encoding. A `LockEntry` pins name, version and the
SHA-256 of that encoding; `lock_entry` computes one but reviews nothing.

## Files

`decode` reads a module file (the `LPMOD001` bytes) and `decode_lock` a
lock file (`LPLOCK01`, then a u32 count and, per entry, name, u32 version
and 32 hash bytes, ascending by name). Both treat the input as untrusted:
the total size is bounded first (`MAX_MODULE_BYTES`, 935,008 bytes, a conservative bound four bytes
above the largest attainable module, and
`MAX_LOCK_BYTES`, 26,636 bytes), every count is checked against the format's limits
and against the bytes left for its records before anything is allocated, every length against the remaining input,
and names are checked for length, UTF-8 and allowed bytes before they are
compared. The decoded value must re-encode to exactly the input, so each
module and lock has one accepted byte form and the lock hash is the hash
of the bytes read. `read_bounded(path, cap)` reads at most `cap` bytes and tries one more, so
a longer file is `Limit` rather than truncated to a prefix that might
itself decode; `link_files` reads the lock and each module that way,
decoding each module as it is read with the same aggregate accounting.
Callers passing bytes directly must bound their own reads the same way.
The byte budgets are not time limits: a FIFO or device path can block, so
`link_files` is for trusted regular-file paths, or for callers that
enforce their own I/O policy. A cap whose value plus one cannot be represented as a `u64` is `Limit`
before opening the file (including `usize::MAX` on 64-bit targets, but
not on 32-bit targets). `link_bytes`
decodes a lock and module files, stops at
the first module past the aggregate budgets, and links.

## Linking

`link(modules, lock)`:

1. rejects the same module name twice: `VersionConflict` when versions
   differ, `ContentConflict` when content differs under one version,
   `DuplicateModule` when identical;
2. requires the lock to be ascending and to pin exactly the supplied
   modules: `Unlocked`, `StaleLock`, `LockMismatch` (version or hash);
3. rejects unknown imports, import cycles (`Cycle`), duplicate item names,
   symbols into modules that are not direct imports (`NotImported`),
   unknown names and private items;
4. orders modules depth-first with names visited ascending, so the result
   does not depend on the order modules are supplied in, and a diamond
   dependency is linked once;
5. flattens all items into one environment in that order and runs
   `trust::audit`, which runs the kernel. A local reference to the item
   itself or a later item becomes a forward global reference and is
   rejected there, as is any ill-typed definition or an importer that
   misstates an imported item's type.

Before anything is encoded, hashed or flattened, `link` checks aggregate
budgets over all modules: at most 4096 nodes, 4096 items and 4096 symbol
entries in total (the kernel's own input bound, `dependent::MAX_INPUT`),
256 modules, 256 imports per module and 256 lock entries. `encode` applies
the same per-module bounds. Exceeding any of them is `Limit`.

`Linked` is an immutable snapshot: its fields are private and read
through accessors, so the trust report always describes exactly the
declarations it was computed from. Any change means a new module, a new
lock entry and a new `link`. The snapshot also keeps the exact lock it was linked against (`lock()`),
for a later persisted index to record and compare. `lookup` inspects the snapshot and also finds
private items; visibility is kept per ordinal (`Name::public`), and import
resolution only ever reaches public items.

The result maps each global ordinal to its qualified name, keeps the
trust report (postulates stay visible through imports), and answers
`dependents(module)`: every module that imports it directly or
transitively and so must be relinked after a change.

## Not yet

Package retrieval and
licensing checks, the type-directed search of #53 over linked libraries,
general unification, Mathlib material and #44 artifacts per theorem. The
SHA-256 here is an in-tree implementation checked against FIPS 180-4 test
vectors; it gives content integrity for the lock, not authentication.
