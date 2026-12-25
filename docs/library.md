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

## Comparing checked snapshots

`old.change_impact(&new)` compares the exact locks of two independently
linked snapshots by module name, version and content hash. It reports
added, removed and changed modules (ascending by name), including a
same-version content change. In the old graph, changed and removed
modules and all their importers are invalidation targets. In the new
graph, changed and added modules and all their importers are recheck
targets. Each list is deduplicated and in its own dependency-first link
order. Empty or identical snapshots produce the corresponding empty
lists. Edges are not mixed between snapshots.

The computation visits each lock and each graph in bounded time
(O((M + E) log M) for M modules and E direct import edges), using O(M)
additional entries, within the existing library bounds. Declared imports
are conservative dependencies even if no item actually references them.
The result borrows both exact locks. It is a module-level invalidation
plan, not incremental linking, a declaration-level minimal affected
set, or permission to reuse proof artifacts or snapshot-local ordinals.
Both snapshots have already passed full linking and kernel audit; any
future linking still requires those checks.

## Structural theorem search (phase 2)

`Linked::theorem_index()` builds an in-memory index borrowing the exact
checked snapshot. `find_theorem(module, item)` finds a public theorem by
qualified name; `matching_theorems(declaration)` returns public theorems
whose types are structurally equal to the type of that checked declaration.
A postulate or private declaration may be the query, but never a returned
candidate. A non-theorem definition is also not a candidate. Invalid
query ordinals return `Malformed`.

The index interns all expression nodes bottom-up using constructor, scalar
value and child classes, preserving de Bruijn indices and global ordinals.
This is the structural matching fragment of #53, extended to linked
libraries with postulates and visibility. Sharing and raw node allocation
do not affect matches; different global declarations remain distinct even
when they have the same unqualified name. Construction uses O(N log N +
D log D) time and O(N + D) storage for N nodes and D declarations, within
the existing link bounds. Query results are in deterministic link order.

Every candidate includes its qualified name, snapshot-local ordinal and
the original trust entry, including transitive axiom/parameter dependencies.
The index exposes the exact lock. It cannot outlive the snapshot and is
rebuilt after relinking. No persisted index is accepted. A result is a
candidate, not permission to import it (direct imports and visibility still
apply) or evidence that it proves a different goal; using it in a new
module still requires linking and kernel checking that module.

There is no beta/delta conversion, unification, partial matching or
cross-snapshot matching. Definitionally equal types may not match.
A missing result does not prove that no applicable theorem exists.

## New proposition queries (phase 2 extension)

`matching_goal(symbols, nodes, root)` accepts a separate expression
arena, where each `Global(k)` is a symbol-table index naming a
`(module, item)` pair. It resolves names against the exact borrowed
snapshot, not caller-supplied global ordinals. Unknown and private names
are rejected, including unused symbol entries. This is a library-wide
public lookup, not a module import permission check.

The query uses only backward child edges in its own arena. The combined
arena and declaration count must fit the kernel's limits, including one
extra sort node and one temporary definition. The kernel checks that the
root is a closed term of type Prop in the linked environment, without
adding an assumption or retaining a declaration. An ill-typed query is
an error, not an empty search result. Unreachable expressions are
checked for reference bounds, not individually type-checked.

After this check, the query reuses the existing structural classes.
A class absent from the library cannot match, nor can any parent
containing it. Results have the same visibility, exact structural
matching and trust rules as declaration queries. The kernel may
exhaust its work budget while checking the combined environment; such
a result is Limit, not absence. There is no proof search or new proof
verification claim, and use of a candidate still requires module linking
and checking.

## Not yet

Package retrieval and licensing checks, persisted
indexes, general unification, Mathlib material and #44 artifacts per theorem. The
SHA-256 here is an in-tree implementation checked against FIPS 180-4 test
vectors; it gives content integrity for the lock, not authentication.

## Native library CLI

The root binary exposes the standalone LPCORE01 and identity-bound LPLTHM01 export/check APIs, and trust and affected-declaration reports (below), without
requiring a frontend or network access. Prepare canonical module and lock
files with the Rust library encoders, then explicitly supply every path:

```sh
lojban-proof library-export lock.lpl user theorem base.lpm user.lpm > proof.lpc
lojban-proof library-check lock.lpl user theorem proof.lpc base.lpm user.lpm
```

The export writes only binary proof bytes on stdout; the check prints a
success line only after linking and rechecking the selected exact canonical
closure. Input paths must be trusted regular files; byte limits do not
bound I/O time. No path is taken from an artifact. The lock is independently
supplied and validated during linking, but LPCORE01 does not embed the
lock or names: equal closures under different qualified names or snapshots
may match. To require the exact library identity, use the bound format:

```sh
lojban-proof library-export-bound lock.lpl user theorem base.lpm user.lpm > proof.lpt
lojban-proof library-check-bound lock.lpl user theorem proof.lpt base.lpm user.lpm
```

The bound commands require LPLTHM01 and compare the independently supplied
full canonical lock and qualified name, then recheck the proof closure.
The two modes do not accept each other's artifact formats and never
automatically downgrade. A different valid lock or name is rejected even
if the standalone proof bytes would match. The check success line names
the exact library identity and proof closure. Neither mode authenticates
a publisher or implements a source-language CLI.
Exit status: 0 success; 2 usage; 3 input rejected or bounded checking could
not complete (not a proof of falsity); 5 read/write or internal demo error.
Diagnostics go to stderr. A diagnostic write/flush failure exits 5 without
a second diagnostic attempt. On Windows redirect binary export to a file
using a byte-preserving shell or process API, not a text console.
Output I/O failure may leave partial bytes;
consumers must require exit status 0 and recheck artifacts. No new proof
rules, external dependencies, or implicit imports are introduced.

### Trust report (#122, part of #43)

```sh
lojban-proof library-trust lock.lpl base assumed base.lpm user.lpm
```

The command links and rechecks the supplied modules against the lock,
exactly as the export commands do, and prints the `trust::audit` entry of
one named declaration. It never reads a stored report. Private items can
be inspected; the visibility is printed. Output is tab-separated ASCII:

```text
LPTRUST-REPORT	v1
target	base	assumed	public	theorem	assumes
lock	base	1	<SHA-256 hex>
lock	user	1	<SHA-256 hex>
dependency	base	axiom	public	axiom
assumption	base	axiom	public	axiom
end
```

The target line gives module, item, visibility, kind (`axiom`,
`parameter`, `theorem`, `definition`) and status: `postulate` for an axiom
or parameter, `closed` when no postulate is in the transitive closure,
otherwise `assumes`. Every lock entry of the snapshot follows, ascending
by name. Then each transitive dependency, and each postulate among them,
in global ordinal order. The final `end` line marks complete output;
consumers must also require exit status 0. Module and item names cannot
contain whitespace, so fields are unambiguous. The order of module file
arguments does not change the output. Exit statuses are as above; an
unknown module or item exits 3 with the fixed diagnostic `UnknownName`. The report describes the classification
in this snapshot only; it does not authenticate a publisher.

### Affected declarations (#131, part of #43 and #48)

```sh
lojban-proof library-affected lock.lpl base axiom base.lpm user.lpm
```

This is the reverse of the trust report: it links and rechecks the same
way, then lists every declaration that depends on the named one, in any
supplied module, private items included.

```text
LPAFFECTED-REPORT	v1
target	base	axiom	public	axiom	postulate
lock	base	1	<SHA-256 hex>
lock	user	1	<SHA-256 hex>
affected	base	assumed	public	theorem	direct
end
```

The target and lock lines, ordering, `end` line and exit statuses are
those of the trust report. The target itself is not repeated in the list,
though it too needs rechecking after a change. An `affected` line ends in `direct` when the
type or value refers to the target itself, otherwise `transitive`. No
`affected` line means that nothing in this snapshot depends on the target;
modules that were not supplied are not considered.

The list says which declarations to look at if the target's type or value
is changed in place, and which theorems rest on an axiom. It describes the
old snapshot only and is not permission to skip any check: the changed
module needs a new lock entry, and linking it rechecks every declaration.
It is not a removal plan either (see `trust::remove`). For a module-level
comparison of two snapshots use `change_impact` above.

## Checked theorem application (explicit arguments)

`Linked::apply_theorem((module, item), symbols, nodes, goal, arguments)`
resolves a public theorem in the current immutable snapshot, never
trusting an index result or a caller-provided global ordinal. The goal
and explicit argument IDs refer to the same separate caller arena, with
public qualified names in the symbol table, as for proposition queries.
All symbol entries and backward child edges are validated.

The method appends a global reference to the selected theorem and one
application node per argument, then checks and audits a new definition
whose type is the independently supplied goal. The resulting declaration
must be a theorem. Zero arguments are allowed; partial applications are
allowed if they prove the stated proposition. Kernel conversion is used
at this stage, so an exact structural search miss need not imply failure
of explicit application. A failed application or exhausted budget is
not a refutation. There is no metavariable inference or unification.

The immutable result retains the original snapshot, selected qualified
name, extended arena, declarations and recomputed trust report. Its last
declaration is the proof; assumptions include those in the goal, theorem
and arguments (including transitive dependencies). The original library
is unchanged. Combined node/declaration counts, including generated
nodes, obey the existing kernel bounds. This is library-wide use in a
temporary checked environment, not a module import authorization or an
automatically persisted declaration. To use it inside a named module,
normal import rules and linking still apply.

### Bounded argument-pool search

`Linked::search_theorem_application` tries one named public theorem with
arguments drawn from an explicit caller-supplied pool of arena node IDs.
It validates the goal independently, removes duplicate pool IDs (retaining
first occurrence), then enumerates spines by length starting at zero and
lexicographically by pool position, allowing repeated arguments. Each
attempt uses `apply_theorem`; only a kernel-checked and audited witness is
returned. The result exposes the chosen IDs, attempt count and checked
proof, or no proof if the finite search space is exhausted. A malformed
goal, bad symbol, inaccessible theorem or budget error is not a search
miss. Kernel argument/type failures are skipped; a kernel or audit limit
stops the search with Limit.

The hard caps are 32 submitted pool entries, 4 arguments and 128 attempts;
the caller can lower arity and attempt bounds (attempts must be positive).
No Cartesian product is allocated. Each attempt may recheck the whole
bounded environment; this is deliberately a small baseline, not a
performance claim. The first success is shortest in this enumeration,
not necessarily the proof with the fewest assumptions or smallest
certificate. There is no general unification, automatic pool synthesis,
ranking by trust, or proof of nonexistence outside the finite pool.

### Type-directed prefix pruning (optional)

`search_theorem_application_pruned` is an opt-in alternative to the
baseline search. It checks the same goal, then probes each actual
application prefix using the kernel's inference and conversion routines
with the already-checked declaration prefix. An ill-typed prefix cannot
be repaired by appending more arguments; a non-function result cannot
take an additional argument. Such branches are not extended. An
unmatched function result is extended in caller pool order. Breadth-first
layers preserve shortest-first ordering among surviving candidates.
Each probe uses bounded scratch state; at most the attempted prefixes
can enter the next layer, without allocating the full Cartesian product.

A probe is only a search hint. On a match the existing `apply_theorem`
rebuilds the witness and runs the full kernel check and trust audit.
Any failure of that final check propagates. Limits from probes or final
checks also propagate (not a proof of absence). The same pool and arity
bounds apply, but the attempt cap counts actual probes, not skipped
descendants or the final full audit. The baseline remains available:
resource budgets can change whether either mode finishes. This is not
general unification or a runtime/memory performance guarantee.
