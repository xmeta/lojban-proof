# Mathlib reference corpus (#51), baseline

This is the **fixed source and reference-side baseline**, not an accepted
Lojban conversion. The denominator is exactly 17 theorems plus 2 separate
structure/typeclass declarations in four modules; target 12 complete
theorem conversions. See corpus.json for explicit candidates, source
locations, SHA-256 and inferred feature gaps. The manifest is fixed before
the conversion experiments; a source name is confirmed by Lean's actual
environment, not just a text match.

## Pinned inputs and rights

Mathlib v4.35.0 at `56a005855ea17e0b0958f73ec801ae140b0a1679`,
Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
The four source files and LICENSE have been checked against both Git blob
IDs and SHA-256, and their Apache 2.0 headers were checked. Upstream
[LICENSE](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE)
and the original file authors (including Yury Kudryashov for AddConstMap)
remain applicable to upstream material. This repository does not vendor
the Mathlib source, binary cache, raw expressions or dependency source
here; the original project code remains MIT. A dependency rights and
redistribution audit is still required before packaging derived assets.

The experiment used the upstream official cache for the dependency closure
of the four modules (896 already cached artifacts unpacked); the eight
Lake dependencies' Git revisions were checked against the pinned manifest.
Cache artifacts are trusted reference-environment inputs, not separately
reproduced from source or cryptographically authenticated by this experiment.

## Reproduction

```sh
# From the lojban-proof root, with installed Lean and gh:
python3 experiments/mathlib/fetch_sources.py target/mathlib-sources
python3 experiments/mathlib/corpus.py target/mathlib-sources
# Prepare a separate checkout; do not update the pinned dependency lock.
git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git target/mathlib4
cd target/mathlib4
test "$(git rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
elan run leanprover/lean4:v4.35.0 lake exe cache get Mathlib/Algebra/AddConstMap/Basic.lean Mathlib/Logic/Function/Basic.lean Mathlib/Data/Nat/Basic.lean Mathlib/Algebra/Group/Defs.lean
cd ../..
PYTHONDONTWRITEBYTECODE=1 python3 experiments/mathlib/run_extract.py target/mathlib4 target/extract-v1
PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s experiments/mathlib -p test_corpus.py
```

The extractor runs Lean directly with a fixed checked package layout and
180-second deadline. It reads the original elaborated types, universe
parameters, direct constants in the type and available value, and Lean's
transitive axiom report. It does not yet export a lossless shared IR or
the full proof/declaration dependency closure. Raw Lean expression repr
is diagnostic only (not a canonical interchange format).

For three reflexive Function theorems, the extractor constructs a fresh
proof using Eq.refl after opening the full original Pi type, checks type
conversion, closes the binders, rejects a direct reference to the target
or open/sorry expression, and submits a fresh theorem to Lean's kernel
with the original universe parameters. It requires an empty axiom audit.
These are reference-side reproofs, not a proof of translation correctness.

## Observed run

See results-baseline.json for all 19 rows, exact input and extractor
hashes, dependency revisions and raw-log hash. Actual run on WSL/Linux:
19/19 source names and elaborated types extracted, 17 theorem bodies
present in the imported environment, 3/17 original-type Lean reproofs
(Function.eval_apply, Function.const_def, Function.onFun_apply).
Whole-process GNU time: 92.33 s, peak RSS 2,320,015,360 bytes.
The three constructed proof repr lengths are recorded separately and
are not binary proof certificate sizes. Per-theorem time/RSS and Lojban
length are unknown. Raw output and time evidence were retained locally
under target/extract-v1; the script regenerates them without publishing
third-party expression payloads.

All 17 theorem conversions, semantic roundtrips and converted proof
checks are NOT_RUN, so the complete conversion success count is 0/17
(not a measured 0% failure rate). The 12-theorem acceptance target is
unchanged. Explicit gaps include universe polymorphism, equality,
structure/record projection, typeclasses, Nat/Int and eliminators.
Original axiom sets are reported (some depend on propext/Quot.sound);
never silently introduce additional axioms. Neither original theorem
import nor reference-side reproof counts as an FLP conversion success.

## Visible declaration dependency audit (separate from baseline)

The new diagnostic walker follows the type and available value references
of each reachable declaration, plus constructor names for inductives.
Names are deduplicated using Lean Name equality; traversal is deterministic
and bounded to 4096 declarations / 65536 categorized edges per root.
It reports the actual reachable names (including the root), references,
value-presence and visible axiom declarations. A forbidden-name check
detects direct and indirect reference to a target, including via aliases,
within this graph. Unknown names and exhausted limits are explicit failure
states, never successful partial closures.

**Scope:** this is a graph of references visible in the imported
environment, not a complete semantic proof-dependency closure. Imported
opaque bodies may be hidden, recursor reduction rules and other metadata
are not independently expanded; the graph compares its visible axioms
with Lean's own `collectAxioms` report (which may use imported summaries).
An agreement flag is not evidence that all hidden dependencies are
known. A forbidden-name miss cannot certify absence of circular reuse or
semantic equivalents. No claim of proof independence, converted theorem,
new kernel rule, or successful Mathlib execution is made by this tool.
The fixed denominator and the original baseline evidence remain unchanged.

Run the real Lean core-only smoke (no Mathlib download):

```sh
python3 -B experiments/mathlib/run_closure.py --smoke target/closure-smoke-new
```

It checks transitive aliases and axioms, a separate proof, inductive
constructor cycles, deterministic graph, exact and exceeded bounds,
missing names, and validation of serialized graph counts/reachability.
The ordinary FLP integration workflow runs this smoke with pinned Lean.
The Python tests independently check graph consistency and malformed
serialized records; they are not a second kernel.

Run the 19-declaration extractor with an already prepared pinned checkout:

```sh
python3 -B experiments/mathlib/run_closure.py target/mathlib4 target/closure-v1
```

It reuses the baseline environment checks, requires exact Lean revision,
does not fetch or update assets, bounds compile and extraction stages
to 180 seconds each, stores raw logs locally, verifies all fixed names
and validates the serialized graph. The new summary records input source
hashes, dependency revisions, raw-log hash, per-declaration status, node
and edge counts, and the axiom agreement flag. Use a new output directory.
No upstream payload or new Mathlib result is committed by this change.

### Diagnostic evidence hardening

The JSON reader rejects duplicate object keys and non-JSON numeric constants.
The validator requires exact fields, nonempty string names, unique name lists,
integer counts (not booleans or floats), compatible declaration flags,
and status-specific records. It still cannot authenticate a graph or
establish that the Lean environment exposed all proof dependencies.

The full runner additionally writes a bounded, deterministic inventory of
compiled files (.olean, .olean.private, .olean.server, .ilean, .ir) under
the configured Mathlib/package library roots, identifying each by relative
path, byte length and SHA-256. It refuses symlink root components (including ancestors) and traversed entries,
and checks the inventory again after execution before producing a summary.
The summary binds the inventory and runner hashes. Limits are 50,000
files, 16 GiB of artifact bytes, and 200,000 directory entries (including
ignored extensions) per inventory; absent library roots
are recorded. This is a local snapshot inventory, not a verified import
trace, a source-reproducibility certificate or authentication of cached
artifacts. The Lean system library, arbitrary concurrent changes between
snapshots and other file types are outside this inventory.


To revalidate saved run evidence (from the same extractor/runner source
revision), without executing Lean again:

```sh
python3 -B experiments/mathlib/verify_closure_run.py target/closure-v1
```

The verifier checks recorded input/source/log/inventory digests, stage
exit codes, package revisions against the fixed baseline, inventory
schema and totals, all 19 raw graph records, summary consistency, and
agreement of the new Lean axiom lists with the earlier baseline. It does
not rehash the installed cache files or authenticate the saved results;
it is a consistency check, not independent proof verification.


### Observed Mathlib visible graph run (2026-12-17 JST)

The pinned Mathlib v4.35.0 source and all eight package revisions were
restored, using 896 existing official cache archives (553 already unpacked,
343 unpacked in the successful preparation run, no new downloads).
The successful cache preparation took 145.88 s after prior bounded
attempts timed out. The complete graph runner exited 0 in 226.60 s
(including pre/post inventory, compile and extraction); no per-root
timing or RSS measurement was made. WSL2, Ryzen 7 3700X, pinned Lean
4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc.

- [Results summary](results-closure-20261217.json): 19/19 visible graphs,
  19/19 visible axiom agreement with Lean, 19/19 Lean axiom agreement
  with the original baseline. No graph LIMIT/MISSING results.
- 4,575 compiled artifacts, 748,181,161 bytes inventoried; before/after
  inventories identical. The raw graph log and inventory are retained
  locally under `target/mathlib-recovery/closure-v1`; their SHA-256
  digests are in the committed summary. The local saved-run verifier
  succeeded. Raw third-party declaration graphs/cache are not redistributed.
- Visible graph size range 5–569 nodes and 7–4,868 categorized edges.
  Required AddConstMap examples:

| Declaration | Visible nodes | Edges | Lean axioms |
|---|---:|---:|---|
| AddConstMap | 12 | 26 | none |
| AddConstMapClass | 17 | 42 | none |
| AddConstMapClass.semiconj | 20 | 66 | none |
| AddConstMapClass.map_const | 45 | 173 | none |
| AddConstMapClass.map_const_add | 30 | 117 | none |
| AddConstMapClass.map_add_nsmul | 445 | 3394 | propext, Quot.sound |
| AddConstMapClass.map_sub_const | 569 | 4868 | propext, Quot.sound |
| AddConstMapClass.map_add_zsmul | 503 | 4186 | propext, Quot.sound |


This is actual execution against the pinned cached environment, not
source-rebuilt/authenticated artifacts or complete semantic dependency
closure. Agreement with Lean's axiom report is not proof of absence of
hidden dependencies or forbidden semantic equivalents. All 17 theorem
translations, meaning-preserving roundtrips and converted proof checks
remain NOT_RUN. The 12-theorem acceptance target is unchanged.

## Experimental polymorphic equality and Function IR (reference side only)

The typed interchange experiment covers the full elaborated types of all
four fixed Function theorems (eval_apply, const_def, onFun_apply and
const_injective). It deliberately does not extend the native Rust kernel,
FLP grammar or claim a Lojban translation. The fixed 17-theorem
denominator is unchanged.

`PolyIR.lean` has a closed set of term constructors: Sort, de Bruijn
variable, allowlisted global with explicit universe arguments, Pi, Lam
and application. The universe algebra preserves zero, successor, max,
imax and indexed parameters. Binder annotations are preserved; cosmetic
binder names are intentionally erased. The only allowed constants are
Eq, Function.eval, Function.const, Function.onFun, Nonempty and
Function.Injective, resolved against the pinned environment. This is not arbitrary Lean source embedding.
Unknown constants, unsupported expression constructors, open variables,
universe metavariables and invalid indices/arity fail closed. Conversion
is bounded to depth below 96, 4096 term/level visits and 16 universe
parameters. JSON serialization is used only for a freshly generated
bounded IR; the derived Lean JSON decoder is not a hardened parser for
untrusted input. The converter is not a type checker. The const_injective
statement also uses the allowlisted constants Nonempty and
Function.Injective and an instance-implicit binder.

The experiment constructs a JSON record from the original type, decodes
it, reconstructs the Lean Expr, and checks structural IR roundtrip and
Lean definitional equality. For the three equality targets, it then
constructs a new Eq.refl witness against the reconstructed type. It
submits that witness to Lean's kernel against both reconstructed and
original exact types, with their original universe parameters. It
requires empty axiom reports and checks the visible dependency graph for
the four fixed target names. A visible
forbidden-name miss does not exclude hidden dependencies or arbitrary
semantic equivalents. No source theorem proof body is copied.
A successful reproof is REFERENCE_IR_REPROVED; it also audits the visible
graph of the fresh theorem against the original exact type. A successful
roundtrip without a constructed proof (const_injective) is
REFERENCE_IR_ROUNDTRIP: the runner submits the identity proof of the
implication `restored → original`, so Lean's kernel checks that the
reconstructed type is well formed and converts to the original type,
without proving the target statement. That fresh declaration is also
axiom-audited and visible-graph checked. Both statuses require an empty
axiom list and
a visible graph. Neither status is STATEMENT_ROUNDTRIP, LEAN_VERIFIED or
DUAL_VERIFIED in the issue's Lojban conversion ledger.

Run the core-only smoke (also in ordinary FLP CI):

```sh
python3 -B experiments/mathlib/run_poly_ir.py --smoke target/poly-ir-smoke-new
```

Run the three real Mathlib declarations with the prepared pinned cache:

```sh
python3 -B experiments/mathlib/run_poly_ir.py target/mathlib4 target/poly-ir-v1
```

The runner checks the pinned source/package environment and exact Lean
revision, uses exclusive output directories and 240s per Lean stage,
checks cache inventories before/after, validates the four fixed result
rows, and records hashes. Raw logs and cache assets remain local. The
core-only smoke also checks the new allowlisted constants, instance and
lambda binder annotations, encode depth failure and rejected arities.

To revalidate saved reference IR evidence without executing Lean again,
pass the saved run output directory:

```sh
python3 -B experiments/mathlib/verify_poly_ir_run.py target/poly-ir-v2
```

The verifier checks that directory's `summary.json` against `recheck.log`
and its `LP_POLY_IR` rows, the `compile-ir`, `compile-audit` and `recheck`
exit codes, `cache-inventory.json` counts and digests, the fixed manifest and
package revisions, and the current source hashes for `PolyIR.lean`,
`RecheckPolyIR.lean`, `ClosureAudit.lean` and `run_poly_ir.py`. It supports
only current-source v2 runs and requires the fixed denominator 17 and
`lojban_conversion: NOT_RUN`. This is a consistency check of saved evidence,
not authentication, independent execution, or proof verification.


### Observed reference IR experiment (2026-12-17 JST)

The fixed cached Mathlib environment was used on WSL2 with Lean 4.35.0.
The complete runner exited 0 in 92.96 seconds, including both cache
inventories and compilation. The 4,575 compiled artifact inventory
(748,181,161 bytes) was unchanged and matched the earlier closure run.
All three stages returned exit 0. The core-only smoke also passed
using the same PolyIR source, including max/imax/succ and binder
annotation checks, invalid indices, unknown constants, duplicate
universe parameters, mutated universe and depth-limit rejection.

| Declaration | Universe parameters | JSON IR bytes | Visible nodes | Axioms |
|---|---:|---:|---:|---|
| Function.eval_apply | 2 | 983 | 4 | none |
| Function.const_def | 2 | 788 | 4 | none |
| Function.onFun_apply | 3 | 1,465 | 4 | none |

All three were REFERENCE_IR_REPROVED: the full original elaborated
types, including universe polymorphism, roundtripped through the
allowlisted IR and both the reconstructed and original types passed
Lean kernel checking of the newly constructed reflexivity witness.
Visible node counts include the fresh theorem. JSON byte counts are
IR statement lengths, not proof or Lojban lengths. No upstream
expression payloads are included in the published results.

Evidence: [summary](results-poly-ir-20261217.json) and
[raw result rows](results-poly-ir-20261217.log). The result rows are
project-generated metadata, not third-party proofs; the recorded
hashes and counts were locally rechecked before publication. The
full cache inventory and process logs remain local. This is not
independent execution or a source rebuild of the imported artifacts.
The earlier baseline's three reference-side reproofs are not three
additional distinct theorems; this experiment adds a structural
roundtrip, not an increase in the Lojban success denominator.
Lojban conversions still NOT_RUN 0/17; Rust verification not run.

### Observed four-target reference IR experiment (2026-12-17 JST)

The same pinned cached Mathlib environment was used on WSL2 with Lean
4.35.0. The complete runner exited 0 in 78 seconds wall time, including
both cache inventories and compilation. The 4,575 compiled artifact
inventory (748,181,161 bytes) was unchanged and matched the earlier
closure run digest. The four-target record is
[results-poly-ir-20261217-v2.json](results-poly-ir-20261217-v2.json)
with [raw result rows](results-poly-ir-20261217-v2.log). The earlier
three-target v1 record is kept unchanged for comparison and its test
still validates it.

| Declaration | Universe parameters | JSON IR bytes | Status | Visible nodes | Axioms |
|---|---:|---:|---|---:|---|
| Function.eval_apply | 2 | 983 | REFERENCE_IR_REPROVED | 4 | none |
| Function.const_def | 2 | 788 | REFERENCE_IR_REPROVED | 4 | none |
| Function.onFun_apply | 3 | 1,465 | REFERENCE_IR_REPROVED | 4 | none |
| Function.const_injective | 2 | 797 | REFERENCE_IR_ROUNDTRIP | 7 | none |

For const_injective, the full elaborated type roundtripped structurally.
Lean's kernel checked the reconstructed type and its conversion to the
original exact type by accepting the identity proof of `restored →
original`. No proof of the target statement was constructed. The fresh
declaration had an empty axiom report and a 7-node visible graph with no
forbidden target reference. It is not counted as a reproof, theorem
conversion, Rust check or Lojban success. Lojban conversions remain
NOT_RUN 0/17; fixed denominator and target 12 are unchanged.

### Source revision binding for saved evidence

The v2 record's `source_sha256` entries are bound to an immutable revision
by [evidence-source-revisions.json](evidence-source-revisions.json): the
main merge commit `73a810708a243c255a75185b0b2bbd80256cbce2`, its tree
`f1c41cf4a7aeed91766a337a850e9da2d48156c9`, and each source file's SHA-256
and Git blob ID. The v1 and v2 evidence files themselves are unchanged.
Future source edits do not invalidate the historical record; each new
result needs its own evidence record and ledger entry. Verify the binding
without executing Lean:

```sh
python3 -B experiments/mathlib/verify_evidence_revisions.py
```

The verifier reads each source blob from Git at the recorded commit and
checks its SHA-256 and Git blob ID against both the ledger and the saved
record. It fails if the commit or tree is missing, including in a shallow
clone. The Proof checks workflow now checks out full history for this
check. It checks Git object consistency only, not authentication of saved
evidence or independent Mathlib execution.

### Independent injectivity checks (#51)

The v2 record above remains historical. This separate experiment proves
injectivity by evaluating equal constant functions at a point obtained
from `Nonempty α`. Elimination stays in Prop and requires no choice.
The proof uses the two binder sorts from the reconstructed type.
For successor injectivity, applying `Nat.pred` to an equality of successors
reduces both sides to the original arguments. Only `Nat` and `Nat.succ`
join the statement IR. The predecessor occurs solely in the witness.
For both targets Lean
checks fresh declarations against both the PolyIR roundtrip and the
original type. Both must have empty axiom reports and no visible dependency
on any of the four v2 targets or `Nat.succ_injective`.

Run from the repository root with the pinned Lean toolchain on Linux.
Each output path must be new.

```sh
python3 -B experiments/mathlib/run_const.py --smoke /tmp/const-smoke
python3 -B experiments/mathlib/run_const.py "$MATHLIB_CHECKOUT" /tmp/const-mathlib
```

CI runs local fixtures (`LP_INJECTIONS_SMOKE_OK`). The kernel must reject
both removing the nonemptiness premise and substituting predecessor for
successor with a declaration type mismatch. IR checks reject a predecessor
reference and an extra universe argument to successor.
The second command requires the prepared checkout described above and
checks both `Function.const_injective` and `Nat.succ_injective`
(`LP_INJECTIONS_MATHLIB_OK`). Neither mode consumes a Lojban sentence or
updates the conversion ledger. The markers distinguish executions and
do not constitute a saved, revision-bound evidence record.

### Experimental PolyIR Lojban profile v0 (#51)

[Saved documents and execution records](surface-v0/) cover six theorems
in three modules. This is a controlled notation experiment. It has no FLP-1
or common Typed IR integration, Rust proof replay, independent natural
language interpretation, or formal acceptance credit. The 17 theorem rows
in summary.json keep the other eleven visible. The two declarations have
no standalone profile mapping. The semiconjugacy example relies on pinned
Mathlib declarations for class semantics. The mandatory map_const and
map_add_nsmul examples remain open.

Each ASCII line is a complete assertion parsed separately by the pinned
PEG. It has form `li N boi cu P` followed by zero to three `li M boi`
arguments. Numerals use canonical decimal Lojban digits. N names the next
expression starting at zero. The final expression states the proposition.
Predicate meanings here are stipulated mathematical conventions. Each
nonliteral argument names a previously completed subtree. Children must
be consumed from the stack in reverse argument order, without sharing,
gaps or leftovers. The last expression must be a term. Limits are 512
lines, 65536 bytes, depth below 48 and at most three universe arguments.

| Predicate | Meaning and ordered arguments |
| --- | --- |
| klesi, basti | Sort(level), bound variable(literal de Bruijn index, nearest binder zero) |
| cmene | Global(symbol, ordered universe list) |
| kampu, fancu | Pi or lambda(binding mode, domain, body) |
| pilno | Application(function, argument) |
| jarco, mipri, tagji, mupli | Explicit, implicit, strict implicit, instance implicit |
| dunli, pruce, stodi, kansa | Eq, Function.eval, Function.const, Function.onFun |
| banzu, frica, kancu, balvi | Nonempty, Function.Injective, Nat, Nat.succ |
| simsa, sumji, stika | FunLike, Add, AddConstMapClass |
| jorne, galfi, pluja, sidju | Function.Semiconj, DFunLike.coe, HAdd.hAdd, instHAdd |
| liste | Zero to three ordered levels |
| claxu, namcu, jmina | Level zero, declaration parameter(literal index), successor(level) |
| traji, jimte | max(left, right), imax(left, right) |

The profile parser receives only the document. It checks categories and
references. Lean supplies the original universe parameter context, checks
exact structural equality including binder modes, decodes in scope, checks
definitional equality and submits both types to the kernel. The witnesses
use reflexivity, constant evaluation, predecessor congruence or a class
projection. For semiconjugacy, the supplied dictionary projects the law
`AddConstMapClass.map_add_const` with the explicit argument order described
in [the design](addconstmap-semiconj-design.md). The proof supplies the
two addition dictionaries explicitly. Swapping them must produce a kernel
application type mismatch. Both visible graphs must exclude all six
targets and both axiom reports must be empty.
The visible graph cannot exclude every semantically equivalent lemma.
Proof strings are diagnostic. Reproduction reconstructs the terms.

Run on Linux with the prepared checkout above, pinned PEG and Rust 1.100.1.

```sh
python3 -B experiments/mathlib/run_surface.py --fixtures "$PEG" /tmp/surface-peg
python3 -B experiments/mathlib/run_surface.py "$MATHLIB" "$PEG" /tmp/surface-full
```

Use new output directories. CI runs the first command and Python regression
tests. The second exports from Mathlib and rebuilds the documents, PEG
reports, decoded terms, kernel audits and summary. A changed binder must
pass PEG and fail with the exact statement mismatch. Check negative.log
in the run directory. The saved peg.log contains only per-line summaries.
Hashes document local inputs and outputs without authenticating them.

### Reference PolyIR negative-kernel experiment

Use a prepared, clean, pinned Mathlib checkout with the compiled cache
already available. No dependency acquisition is performed by this runner.
From the repository root:

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 python3 -B \
  experiments/mathlib/run_poly_ir_negative.py \
  /path/to/mathlib4 target/poly-ir-negative-new
```

The output directory must not exist. The runner checks the pinned source,
package and Lean identities, inventories the compiled cache before and
after, and bounds compilation/execution to 240 seconds per stage. It
requires exactly four successful identity-conversion controls followed by
the respective fixed mutation rows (21 in total). For each mutation a
scratch kernel environment checks the mutated arrow type first; the
returned environment is discarded, never used for the proof test. The
original kernel environment checks the identity witness against the
mutated type. Only explicitly recognized typed kernel diagnostics count
as rejection. Resource, interruption and unexpected internal failures
abort the run. Rows distinguish ill-typed statements, well-typed but
nonconvertible statements, and well-typed non-propositions. The final
marker, ordered unique rows and typed rejection categories are validated
before writing the summary. Source, raw log and inventory hashes are
recorded; this is not source-build authentication or a conversion result.
Routine CI runs Python validation tests, not this prepared-Mathlib suite.
The local raw log and summary are project-generated diagnostic metadata;
compiled Mathlib artifacts and full cache inventory stay local.

Observed WSL2 run on 2026-12-18: source revision
`75b347830eb605380480c862de979f7bf939f676`, tree
`978d9f89087f57de37595a9445522326414e6f21`. The tested Lean and runner
source bytes match their hashes in the recorded summary. Both stage exit
files contained literal 0 LF; both stderr files were empty. All four
positive identity controls were accepted; 21 unique mutations were
rejected: 15 ill-typed and 6 well-typed nonconvertible, zero well-typed
non-propositions. The inventory was unchanged (4575 files,
748181161 bytes). The committed [raw log](results-poly-ir-negative-20261218.log)
and [summary](results-poly-ir-negative-20261218.json) contain only
diagnostic metadata; the full inventory stays local in
`target/negative-v2`. Their raw/source/inventory digests and stage status
were locally checked. This is reported local execution, not independent
reviewer execution. Conversion remains NOT_RUN, 0/17.

This record is historical, as for the v2 record above. Its recorded
`PolyIR.lean` hash (`95a74269…`) is the file at the tested source revision
`75b347830eb605380480c862de979f7bf939f676`. Merging main later added
`Ref` constructors to `PolyIR.lean`, so the current file no longer has
that hash. `RecheckPolyIRNegative.lean` and `run_poly_ir_negative.py`
are unchanged.

Rerun on the merged sources on 2026-12-25 (#133), Ubuntu 24.04 Linux:
source revision `d1036870d843e78d49896e8e19c6e7a385223f8e`, tree
`ed63ffe90a431bf73893931f0ea2f7739a7ce08e`, which merges main
`d464d66f` into this branch. The three recorded source hashes match the
files at that revision, including the current `PolyIR.lean`
(`b74df976…`). The official binary cache was unreachable from that
environment, so the pinned checkout (same Mathlib, Lean and eight package
revisions as above) was compiled from source with
`MATHLIB_NO_CACHE_ON_UPDATE=1 lake build` for the four manifest modules;
nothing was fetched by the runner. The inventory therefore differs from
the cached one (4480 files, 737533194 bytes) and was unchanged by the
run. Both stage exit files contained literal 0 LF and both stderr files
were empty. The result is the same: four controls accepted and 21
mutations rejected, 15 ill-typed and 6 well-typed nonconvertible. The raw
log is byte-identical to the 2026-12-18 one. The new
[raw log](results-poly-ir-negative-20261225.log) and
[summary](results-poly-ir-negative-20261225.json) are bound to the current
sources by a regression test. This is still reported local execution,
not independent reviewer execution, and routine CI still does not run
it. Conversion remains NOT_RUN, 0/17.
