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
must have checked bodies and there is no axiom constructor in this
version, explicit axiom dependencies are empty. Local Pi parameters are
not global axioms. The API also provides exact structural type matching
within a verified environment (not unification) and reverse dependency
invalidation sets. These are initial library primitives, not a package
manager or a version-resolving import mechanism.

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
