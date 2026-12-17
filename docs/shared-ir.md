# Shared IR, phase 1 (#42)

This is a deliberately limited integration step, not a new logic or a
completed common frontend. The existing dependent kernel's Expr/Definition
representation is reused; no new typing rule is introduced.

| Legacy representation | Shared representation |
| --- | --- |
| proposition atom | de Bruijn variable bound by an explicit Prop parameter |
| implication | non-dependent Pi (codomain shifted under the new binder) |
| proof hypothesis | de Bruijn variable |
| introduction | Lam with explicit domain |
| application | App |
| FLP-1 universal quantification | Pi (existing lowering) |
| FLP-1 existential quantification | unsupported by the Rust fragment |

The shared builder checks backward edges and the 4096-node input bound.
It does not establish typing, scoping, or theoremhood. Only a successful
closed dependent-kernel check in the empty global environment does so.
The implication adapter first checks legacy input shape and reachable
proof annotations with the M0 kernel, then lowers the goal and witness
separately. Unreachable nodes are not claimed proved. Its caller
supplies a strictly increasing list of proposition IDs covering the entire
submitted type arena (including unused types). The first ID denotes the
outermost Prop parameter. Every arrow adds a binder, even if its codomain
does not depend on it. The resulting type and value are wrapped in the
same parameter order using Pi and Lam respectively. The translated witness
is a candidate until the dependent checker accepts it.

Construction is deterministic for identical inputs, not a canonical
serialization or a test of definitional equivalence between arbitrary
arenas. Expansion is bounded by 4096 nodes and depth/scope below 64;
the dependent kernel can impose tighter limits during verification.
An adapter limit is inconclusive and does not change the original M0
verdict. No automatic fallback or new proof status is added to FLP-0.
FLP-1 now uses the shared builder and closed-check entry point, preserving
its existing formula lowering, scope rules, search, and result categories.

Run `cargo test --locked --offline --test shared_ir` for explicit binder
shape, cross-kernel witness, malformed-input and limit checks. The regular
FLP-1 integration suite exercises the migrated builder with the pinned PEG
and Lean. The M0 gate makes the witness translation a preservation check,
not an independent comparison of M0 rejection behavior.

The [LPCORE01 certificate](proof-certificate.md) adds canonical structural
serialization and a shared Lean renderer for checked declarations.
Remaining #42 work includes source-occurrence maps, profile-level mappings,
canonical serialization, common Lean elaboration/rendering, interactive
integration, and explicit coverage/differential corpora. Homogeneous Eq,
Refl and endpoint-dependent transport are available in the in-memory
dependent arena (see dependent-core.md). LPCORE02/LPFLP102 support equality proof certificates; full proof-dependent J,
equality-bearing library modules, structures, type classes,
shared surface integration and inductive eliminators required for
#51 Mathlib remain incomplete. No Mathlib theorem is
claimed converted or verified.

## FLP-0 goal occurrence trace (v1)

Run with the pinned parser checkout described in [the FLP-0 guide](flp0-auto-proof.md).

```sh
bash experiments/flp0/run-e2e.sh target/peg --explain-ir "lo du'u broda kei cu nibli lo du'u broda kei"
```

The native command follows the checked goal's actual Pi edges. Standard
output is TSV, with the whole formula first, then domain before codomain.
The existing `--explain` format is unchanged. Each row records one Prop
subformula in the accepted canonical ASCII subset of UTF-8.

- `profile` identifies the FLP-0 mapping revision. `occurrence` is the
  postorder ID from the original source map. `bytes` is a zero-based,
  half-open range into the input. `source` is its exact slice.
- `shared_id` is local to this uninterned goal. For `Pi`, `args` lists
  domain and codomain shared IDs. For `Var`, it is the de Bruijn index.
  The three synthetic Prop binders P0, P1, P2 have no source spans and
  are omitted. `local_depth` counts only enclosing implication codomains.
  Thus the two occurrences of broda in the example refer to the same
  parameter at indices 2 and 3. See the [nested fixture](../experiments/flp0/trace-v1.tsv).

The command checks that the closed proposition is well formed. It runs
neither proof search nor Lean. No trace is emitted on rejection or limit.
IDs do not identify nodes in a normalized certificate. FLP-1, interactive
proofs and diagnostics for rejected input still need separate mappings.

A separate experimental `universe::check` supports shared symbolic
universe parameters in memory; it does not extend the shared surface
IR or certificate formats. See dependent-core.md for the bounds and
semantic level comparison.


The separate `polymorphic::check` specialization API checks explicitly
instantiated prior definitions in declaration-local universe scopes.
It does not yet provide a shared surface IR, persistent certificates,
or direct Mathlib conversion. See dependent-core.md.
