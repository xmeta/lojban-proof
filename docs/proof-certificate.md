# LPCORE01: experimental checked environment certificate

Partial delivery for #42, #43, #44 and #48. This is the transparent,
monomorphic Pi/Lam/App/Sort fragment of the existing dependent kernel.
No additional typing rules, implicit axioms or external declarations
are admitted. A declaration whose type has sort zero is a theorem;
other checked declarations are definitions. This classification does
not say that a proposition is true in the empirical world.

## Binary format

All integers are unsigned 32-bit little-endian. The eight-byte magic
`LPCORE01` is followed by node count and declaration count. Each node
is a tag byte and two integers:

| Tag | Node | First field | Second field |
|---|---|---|---|
| 0 | Sort | universe level | zero |
| 1 | Var | de Bruijn index | zero |
| 2 | Global | prior declaration ordinal | zero |
| 3 | Pi | domain node | body node |
| 4 | Lam | domain node | body node |
| 5 | App | function node | argument node |

Each declaration is two integers: type and value node. Every compound
node references only earlier nodes. There are 1–4096 declarations and
at most 4096 nodes; there are no optional fields or trailing bytes.
Maximum length is 69,648 bytes. Unknown versions and tags are rejected.

Canonicalization walks declarations in their given order, visiting
type before value and left child before right child; it interns identical
structural nodes, removes unreachable nodes and renumbers in postorder.
De Bruijn indices are preserved, not interpreted without a binder
context. No beta/delta equivalence is claimed for the bytes. The input
is checked before normalization and the result is checked again.
The decoder rejects noncanonical encodings. The checker is still
resource-bounded; reaching a bound is not a logical refutation.

The dependency audit includes both declared types and values and computes
sorted direct and transitive declaration ordinals. Since declarations
must have checked bodies and the format has no postulate tag,
explicit axiom dependencies are empty. Environments with explicit
postulates are audited by `trust::audit` (docs/dependent-core.md, #61)
and cannot be encoded as LPCORE01. Local Pi parameters are
not global axioms. The API also provides exact structural type matching
within a verified environment (not unification) and reverse dependency
invalidation sets. These are initial library primitives, not a package
manager or a version-resolving import mechanism.

The `slice INDEX` CLI/API exports a checked standalone LPCORE01 certificate
for one selected declaration and its complete transitive dependency closure.
References in both types and values count; global ordinals are remapped in
the original relative dependency order. The output is independently
canonicalized and checked from an empty environment. Unrelated definitions
do not change the resulting bytes; insertion/removal within the closure,
changes to declaration types or bodies, or changes to dependency order
can change them. This is a canonical closure identity, not a named module
or a beta/delta-equivalence fingerprint. For a portable identity compare
the complete bytes or a separately trusted SHA-256 digest. The extractor
does not trust a stored dependency report.

## Reproduction

```sh
cargo build --locked --offline --example proof_certificate
target/debug/examples/proof_certificate demo > demo.lpc
target/debug/examples/proof_certificate verify < demo.lpc
target/debug/examples/proof_certificate lean < demo.lpc > Proof.lean
bash scripts/check-certificate.sh
```

The final script uses the installed pinned Lean 4.35.0 and checks both
the generated declaration and an independently specified goal; it
requires an empty axiom audit. The CLI's Lean mode only renders a candidate,
and explicitly reports LEAN_NOT_RUN.

The FLP-1 binary built by the existing fixed PEG integration can also
export a certificate in its `certificate ENV INDEX SOURCE` mode.
It uses the same parsed document and checked Rust witness as the existing
Rust path; stdout is binary and stderr identifies the selected statement
and source span. The test suite reparses a real Lojban example, compares
the resulting certificates, and checks unsupported and unproved cases.
The shell runner's existing public modes are unchanged. The certificate
itself does not bind source bytes; to establish correspondence, reparse
the same source and environment and compare the exported bytes. Statement
span diagnostics are not a full occurrence-level IR source map.

The artifact does not authenticate the publisher or an externally intended
goal. A different valid certificate may prove a different proposition;
verify an externally trusted digest or compare its checked type with the
intended statement. The binary payload has no cryptographic integrity
metadata yet. Versioned module IDs, dependency locks, source bindings,
explicit axioms, general Lean elaboration, equality, structures, type
classes, and Mathlib conversion remain outside this initial format.

## LPFLP001: source-bound FLP-0 envelope (experimental)

The opt-in native FLP-0 CLI reuses the existing LPCORE01 verifier rather
than defining a second proof calculus. The receiver supplies the intended
canonical Lojban source independently. The CLI fully parses it using the
fixed PEG revision and the existing FLP-0 profile, then checks both the
embedded source bytes and the single theorem's canonical structural type
against the independently lowered, closed shared IR goal. The verifier
does not invoke proof search or Lean; it rechecks the stored witness.
The goal always quantifies P0, P1, P2 in that order, as in legacy FLP-0.
Different valid proofs of the same exact structural type may be accepted;
different goals, additional declarations or noncanonical payloads fail.

Binary layout: eight bytes `LPFLP001`, two little-endian u32 lengths
(source, core), exact UTF-8 source bytes, canonical LPCORE01 bytes.
The magic fixes this experimental FLP-0 contract; no arbitrary profile,
path, executable code, trust flag, trailing data or external dependency
is admitted. Source max 4096 bytes, core max 69648 bytes, total max 73760.
Source spans are recomputed by the existing parser, not trusted from an
artifact. Unknown versions, truncated/oversized inputs and invalid proofs
are rejected. This binds the intended source and proposition, but does
not authenticate a publisher or supply an external cryptographic digest.
Use an independently trusted SHA-256 if exact artifact identity (rather
than proof of the intended theorem) is required.

```sh
source="lo du'u broda kei cu nibli lo du'u broda kei"
bash experiments/flp0/run-e2e.sh /path/to/pinned/lojban_peg_rs --certificate "$source" > proof.lpf
bash experiments/flp0/run-e2e.sh /path/to/pinned/lojban_peg_rs --check-certificate "$source" < proof.lpf
sha256sum proof.lpf
```

The browser demo offers the same bytes for download after a checked proof
(see [web/README.md](../web/README.md), #63); its CI rechecks real downloads
with this native verifier.

The integration suite exports twice, rechecks in a separate process,
rejects substitution of another valid theorem even with a forged source
header, and checks the exact inner witness in Lean against an independently
written goal and empty axiom audit. The existing FLP-0 default output,
LPCORE01 verifier and FLP-1 modes are unchanged. Full
source occurrence mapping for all profiles, a unified frontend artifact
schema, stable dependency identities/hashes and nonempty axiom policies
remain open; this is a scoped step toward #42–#44, not their acceptance.

## LPFLP101: source and environment bound FLP-1 envelope

The native FLP-1 runner adds opt-in `bound-certificate` and
`check-bound-certificate` modes. Both use exactly one bounded read of the
caller-supplied TSV environment and one complete document elaboration.
The check operation independently lowers the selected closed proposition
to the shared Pi fragment, verifies its Prop type and rechecks the stored
LPCORE01 witness; no proof search or Lean execution is performed.
Equality-free raw `certificate` output and LPCORE01 format remain unchanged.
Equality-bearing statements use the v2 formats below.

Layout: eight-byte magic LPFLP101, four little-endian u32 fields (environment
byte length, source byte length, core byte length, zero-based statement
index), exact UTF-8 environment bytes, exact UTF-8 source bytes, canonical
LPCORE01. Bounds: 32768, 16384, 69648 bytes respectively, total 118824 bytes.
The receiver must independently supply the intended environment, source
and statement index. Exact byte comparisons deliberately distinguish even
semantically equivalent but edited environments or documents. Source
references are resolved afresh, never trusted from an artifact.
The checker rejects a forged selection whose proof proves a different
structural proposition. Existentials remain unsupported in Rust.
Different names/domain labels can lower to isomorphic closed types; a
self-consistent rewrite is not authenticated original identity. Compare
the complete artifact to a separately trusted SHA-256 for that purpose.
The runner enforces a finite execution deadline; it does not execute any
code or open any path supplied by the artifact.

```sh
bash experiments/flp1/run.sh /path/to/pinned/lojban_peg_rs bound-certificate env.tsv 0 "$source" > proof.lpf
bash experiments/flp1/run.sh /path/to/pinned/lojban_peg_rs check-bound-certificate env.tsv 0 "$source" < proof.lpf
sha256sum proof.lpf
```

The integration test independently checks the inner witness against a
written Lean reference proposition and empty axiom audit. These two
profile envelopes do not yet implement full occurrence maps, an external
dependency lock, explicit axioms or a unified schema covering Mathlib.

## Exporting a linked theorem (#44 / #48)

`certificate::export_linked_theorem(&linked, module, item)` extracts a
public checked theorem and its complete type/value dependency closure
from an immutable linked library. The result is an ordinary LPCORE01
certificate, with the selected theorem last and original global ordinals
remapped. It excludes unrelated declarations, even unrelated postulates.
A missing name, private target, non-theorem, any transitive postulate or
private dependency is rejected. The latter is a conservative export
policy, not a claim that module privacy constitutes confidentiality.
The extracted closure is checked again by the existing certificate encoder.

A receiver can use `verify` to check the standalone proof or use
`verify_linked_theorem(&linked, module, item, bytes)` to also compare
its canonical bytes with the closure independently selected from the
receiver's checked library. This second API requires the exact canonical
proof closure, not merely the same proposition. A different valid proof
of the same proposition can therefore be rejected. No search is invoked.

LPCORE01 has no module name, version, original lock or source envelope.
Equal closures from distinct snapshots can yield identical bytes; the
receiver's explicit snapshot and qualified name select the expected
closure, not authenticated publisher identity. This does not implement
external assumption certificates, full library artifact identity, or
automatic publication/license checks. All existing bounds still apply.

### Exact library identity envelope (LPLTHM01)

The standalone LPCORE01 format deliberately does not identify the library
or theorem name. For receiver-selected exact snapshot verification,
`export_bound_linked_theorem` wraps it in LPLTHM01. The binary layout is:

- 8 bytes magic `LPLTHM01`;
- four little-endian u32 lengths (lock, module, item, LPCORE01);
- canonical LPLOCK01 bytes, module name bytes, item name bytes, and the
  exact standalone LPCORE01 bytes, in that order.

Each field must be nonempty and within its existing format bound. The
maximum total is 24 + 26636 + 128 + 69648 = 96436 bytes. The decoder
rejects unknown magic, oversize fields, truncation and trailing data;
the receiver supplies an independently checked Linked snapshot and
qualified name, compares the complete canonical lock and name bytes,
then independently verifies and compares the exact proof closure.
No envelope field chooses the library or target or initiates file access.
The full lock is deliberately conservative: a change to an unrelated
module invalidates the envelope even when its proof closure is unchanged.
It is still not publisher authentication: someone who knows a different
valid target and snapshot can construct a new matching envelope. A
receiver who requires artifact identity must compare a separately trusted
digest. The existing standalone format and export policy are unchanged.


## LPCORE02 and LPFLP102: equality-bearing certificates

The new standalone format `LPCORE02` is opt-in through `encode_v2`
and `verify_v2`. Existing `encode` and `verify` still mean LPCORE01
only, with the original byte limit and exact encoding. LPCORE02 uses
the same eight-byte header, two count fields and declaration records,
but each node is one tag byte followed by **three** little-endian u32
words. Tags 0–5 retain their meaning, with the third word zero.
The new tags are:

| Tag | Node | First | Second | Third |
|---|---|---|---|---|
| 6 | Eq | left | right | zero |
| 7 | Refl | operand | zero | zero |
| 8 | Transport | motive | base | equality proof |

All unused fields must be zero. Every child must point strictly
backward. The limits remain 4096 nodes and 1–4096 definitions;
maximum length is 86,032 bytes. The encoder type-checks before and
after canonicalization; the verifier independently checks the decoded
environment, requires the exact canonical re-encoding, and recomputes
all type/value dependencies. Transport traverses its three children
in motive/base/proof order. Dependency slicing retains the original
version, including for a v2 slice with no equality. A v2 proof may
contain only v1 nodes; the explicit standalone APIs still distinguish
the two versions. No postulate or trust flag is accepted.

The FLP-1 raw certificate exporter selects LPCORE02 for a lowered goal
containing equality, otherwise LPCORE01. Bound export selects
LPFLP102/LPCORE02 for equality and LPFLP101/LPCORE01 otherwise.
LPFLP102 has the same four length/index fields and exact environment
and source bytes as LPFLP101. Its maximum length is 135,208 bytes.
The checker independently lowers the caller's intended goal and
requires envelope version, core version, exact selection and exact
structural type to agree. It does not invoke the candidate generator
or Lean. Noncanonical bytes, mixed versions, forged source/selection
bindings with a different theorem, and invalid proofs are rejected.
This is binding to the receiver's supplied intent, not authentication.

For example:

```sh
source="lo du'u ko'a cu du ko'e kei cu nibli lo du'u ko'e cu du ko'a kei"
printf "ko'a\t-\tA\nko'e\t-\tA\n" > env.tsv
bash experiments/flp1/run.sh /path/to/pinned/lojban_peg_rs bound-certificate env.tsv 0 "$source" > equality.lpf
bash experiments/flp1/run.sh /path/to/pinned/lojban_peg_rs check-bound-certificate env.tsv 0 "$source" < equality.lpf
```

Standalone `proof_certificate verify-v2` and `slice-v2 INDEX` accept
only LPCORE02 on stdin; the old modes retain LPCORE01. The explicit `lean-v2` mode verifies LPCORE02 before rendering each
stored expression structurally as Lean source: Eq, Eq.refl and Eq.rec
with an endpoint-dependent motive. Generated binder names cannot
capture the original de Bruijn variables. V2 uses transparent
definitions, including proof-valued definitions, to preserve native
delta reduction, and explicitly enables kernel checking. Existing
v1 rendering is unchanged. The renderer does not execute Lean.
The FLP-1 integration suite separately checks the rendered exact
stored native witness using pinned Lean, an independent expected
type and an empty axiom report; it does not replace that witness by
a tactic proof. It is a bounded differential test, not a general
mechanized equivalence of the two kernels. Linked library
formats, finite-model artifacts and FLP-0 are unchanged and do not
gain equality support. Full J and symbolic universes are not encoded.
