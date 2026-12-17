# FLP-1: deterministic reference experiment

This is a separate opt-in research profile (#30–#33). FLP-0, the browser
and existing proof formats are unchanged. The pinned PEG is the grammar
authority; a complete successful parse is necessary but not sufficient.

## Supported semantics

| Construct | Profile rule |
|---|---|
| `broda` … `brodu`, `xi` | Separate families/base names; no index differs from index zero. Decimal PA digits only, leading zeros normalized, glued XI/PA accepted only where PEG provides separate leaves. |
| `cei` | Root, unquantified, single assignment from an already elaborated atom. Inherits its predicate and complete place vector. Duplicate, forward or self reference fails; explicit x1/x2 replaces the corresponding inherited place. |
| `ro`, `su'o`, `zo'u` | Explicit prenex binding; all/existential quantification over named typed individuals and unary/binary predicates. Same-scope rebinding rejected; embedded abstraction has its own lexical scope. |
| `go'i`, `go'e`, `go'i xi n` | Previous main bridi at offsets 1, 2, n>0; fully resolved earlier proposition only. Embedded bridi uses the same main history. No implicit proof reuse. |
| `go'a`, `go'u`, `go'o`, `nei`, `no'a` | Rejected: this profile supplies no deterministic finite meaning. |
| `lo du'u P kei cu nibli lo du'u Q kei` | Explicit implication as in FLP-0. |
| `x cu du y` | Homogeneous identity of two explicitly typed individual references in the same domain. Lean Eq and native Eq/Refl/Transport; bounded native equality-path synthesis and v2 proof certificates; countermodels unsupported. |
| Other syntax | Fail closed (including tense, negation, `ra'o`, quotations, implicit quantification, ambiguous scope, additional places and nondecimal subscripts). |

The explicit type environment is TSV (name, index or `-`, ordered
domains). It is metadata, not a new Lojban grammar. A and B are abstract
Lean Type parameters. Individuals have exactly one domain; predicates
have one or two domains. The experimental primitive signature table is
limited to blanu/xunre/pelxu (unary) and prami (binary). It does **not**
assert real-world facts or pretend to implement the full dictionary.
ko'a-series symbols are declared external parameters; da/de/di and
bu'a/bu'e/bu'i require explicit binders. No implicit existential reading.
Each statement is elaborated in isolation except for deterministic
alias/history references; a document does not assert its earlier
statements as proof assumptions. Quantified main statements cannot be
used as discourse antecedents.

### CEI antecedents and inherited places (#40)

[CLL 7.5, examples 5.5–5.6](https://lojban.github.io/cll/7/5/) describes
pro-bridi assignment with `cei` and inheritance of the antecedent sumti;
[CLL 7.6](https://lojban.github.io/cll/7/6/) also describes long-term
reference via `go'i cei broda`. In this restricted profile an assignment
captures a fully resolved typed atom, not a proof or just a predicate name.
For example, after `ko'a cu prami cei broda ko'i`:

| Reference | Resolved equivalent |
|---|---|
| `broda` | `ko'a cu prami ko'i` |
| `ko'e cu broda` | `ko'e cu prami ko'i` |
| `broda ko'o` | `ko'a cu prami ko'o` |
| `ko'e cu broda ko'o` | `ko'e cu prami ko'o` |

The omitted initial x1 and explicit following x2 follow
[CLL 9.2](https://lojban.github.io/cll/9/2/). Each override is type checked.
Re-aliasing a resolved atom is allowed at document root; definitions are
immutable and cannot point forward. The above examples use the experimental
binary signature A,B for prami, with ko'a/ko'e of type A and ko'i/ko'o of type B.
CLL permits broader selbri/tanru, descriptions, contextual referents,
tense/negation inheritance and explicit `ra'o` recontextualization. These are
not approximated by the profile: unsupported syntax, incomplete antecedents
and wrong-domain arguments are rejected. This comparison is limited to the
specified fragment and is not a proof of full CLL translation soundness.

The fixed parser greedily consumes PA tokens after XI: e.g.
`ro bu'a xi pa ro da` parses the second ro as part of the index.
Use `boi` before the next quantifier, not a heuristic split.
Ordinary whitespace is a single ASCII space, with the explicit .i
boundary and supported joined numeric compounds. Full byte consumption
and bounded balanced AST validation are mandatory.

References carry original source byte spans, exact immutable document
revision (source plus canonical type environment), and target ordinal.
Every call rebuilds the document; no proof or AST cache is reused.
The same source/environment after undo has the same identity but is
checked anew. Bound IDs and generated Lean names avoid textual capture.
No claim of general proof search, complete CLL semantics or formal
soundness of the translation is made.

## Reproduce

```bash
printf "bu'a\t-\tA\nda\t-\tA\n" > /tmp/flp1-env.tsv
bash experiments/flp1/run.sh /path/to/pinned/lojban_peg_rs verify /tmp/flp1-env.tsv 0 \
  "ro bu'a ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'a kei"
bash experiments/flp1/run.sh /path/to/pinned/lojban_peg_rs
```

The runner builds with locked offline dependencies, checks the PEG commit
and checksum, runs tests, and invokes installed Lean 4.35.0. Lean must
exit 0 with exactly the empty axiom dependency report. The Rust
dependent kernel checks generated Pi/lambda terms in the shared
forall/implication/reflexivity subset; existentials remain explicitly
Rust-unsupported. Native equality search is incomplete; equality-bearing
proof certificates use LPCORE02/LPFLP102, while countermodels remain unsupported. Search is intentionally bounded
and incomplete; a failure to find a proof is not a disproof. The raw
Lean emission is a candidate, not verification. The combined verifier reads
one bounded regular environment file and elaborates once; both backends use
the same immutable document and selected statement. It rejects special files
and bounds the combined process even if the path changes during open.
Separate invocations after edits are separate verification results.

For `verify`, exit 3 denotes a rejected frontend input, 4 a frontend
deadline or forced kill, 5 an unexpected frontend process or status,
7 a Lean timeout, 8 a missing toolchain or failed Lean invocation, and
9 a failed axiom audit. Exit 0 alone indicates successful combined
verification; build/setup errors also fail before any proof is emitted.

Limits: 16 KiB source, 32 KiB environment, 8192 AST nodes, 192 AST
depth, 64 index digits, 256 declarations/binders/aliases/statements,
48 elaboration/render depth, 4096 Rust input nodes, bounded Lean
heartbeats/time. Earlier parser/kernel limits can reject an input sooner.

References: CLL
[pro-bridi (7.5–7.6)](https://vrici.lojban.org/~gleki/cll/build/xhtml_chapter_chunks/chapter-anaphoric-cmavo.html),
[quantification (16.13–16.14)](https://vrici.lojban.org/~gleki/cll/build/xhtml_chapter_chunks/chapter-quantifiers.html),
[subscripts (19.6)](https://la-lojban.github.io/uncll/uncll-1.2.13/xhtml_section_chunks/section-subscripts-general.html).
The profile intentionally restricts the standard's contextual,
implicit and more general forms.

## Checked FLP-1 goal trace (#42)

```sh
printf "ko'a\t-\tA\nblanu\t-\tA\n" > target/goal-env
bash experiments/flp1/run.sh target/peg explain-ir target/goal-env 0 "lo du'u ko'a cu blanu kei cu nibli lo du'u ko'a cu blanu kei"
```

The selected statement is lowered by the same function used to compare
bound certificates. Rust checks that the closed goal has type Prop.
No proof is synthesized and no Lean process runs. A well-formed goal may
be unprovable. Existentials return IR_UNSUPPORTED_EXISTS with exit 3.
Equality-bearing goals use FLP-1/v2 with an additional Eq node tag
(two backward child IDs); existing equality-free traces remain FLP-1/v1.

[TSV v1](../experiments/flp1/goal-v1.tsv) starts with FLP-1/v1, statement
index, half-open source byte range and root ID. Reference rows give the
use span, target statement index and target span. Node rows list local
arena ID, constructor and arguments. Sort takes a universe level, Var a
de Bruijn index, Pi a domain and body, App a function and argument.
The trace includes environment binders. Retain the exact input environment
and source for interpretation. Spans identify statements and references,
not every subexpression. IDs are local to this lowering.

### Homogeneous equality (Lean and limited native backend)

`ro da zo'u da cu du da`, with explicit metadata `da	-	A`, elaborates
to `∀ (b0 : A), b0 = b0`. The profile accepts bare `du` only with
explicit `cu` and exactly one resolved named individual on each side,
both of the same declared domain. This denotes Lean's built-in
homogeneous equality, not an arbitrary predicate in the environment.
No implicit places, cross-domain equality, predicate equality,
subscripted du, CEI assignment to/from equality or other modifiers
are accepted. An unmodified earlier equality can be referenced via
the existing history rules, without adding a proof assumption;
place overrides remain unsupported for equality. Alpha comparison
preserves both ordered operand identities and binder scopes.

Lean proof generation tries reflexivity, existing assumptions and
bounded symmetry/transitivity search; Lean checks the actual candidate
and audits axioms. Failure to synthesize a proof is not a refutation.
The native dependent kernel checks Eq formation, Refl introduction
and restricted endpoint-dependent transport. The FLP-1 candidate
generator first reuses exact matching hypotheses and reflexivity.
For distinct individual endpoints it performs deterministic breadth-first
search on the undirected graph of active, explicitly introduced atomic
equality hypotheses, using resolved symbols (not spellings) and the
current homogeneous domain. It reconstructs a shortest path in input
hypothesis order, reverses edges by a checked transport of reflexivity,
and composes the path with transport. The generated witness must pass
the native kernel against the independently lowered goal. Quantified
or compound hypotheses are not graph edges; earlier statements are not
implicit assumptions. Atomic predicate substitution is also supported (below). No arbitrary
rewriting, function-valued surface terms, or equality saturation is implemented.

The graph admits at most MAX_DEPTH (48) hypotheses and at most 97
vertices, including the start. At most 97*48 hypothesis scans are
performed, with bounded linear membership checks; witness construction
and checking remain subject to the existing arena, kernel fuel and
depth limits. A disconnected graph yields NotFound, not a refutation;
resource exhaustion yields Limit. This is completeness for undirected
reachability in the explicitly admitted graph, not proof-search
completeness for FLP-1 or Lean.

Regression tests enumerate all 64 subsets of the six directed
non-self edges on three same-domain individual parameters and all nine
ordered equality goals. Real PEG elaboration plus kernel checking
agrees with an independent Floyd-Warshall reachability calculation
(534 accepted, 42 NotFound). Additional tests cover four-hop paths,
cycles, deterministic shortest-path tie breaking, exact graph cap,
shadowing, unrelated domains, and non-atomic or historical hypotheses.
The combined verifier reports RUST_VERIFIED or RUST_NOT_FOUND separately
from LEAN_VERIFIED. The independent native goal trace also checks the
proposition without proving it. Equality-bearing proof certificates use LPCORE02/LPFLP102; the legacy
formats cannot carry equality and the checker rejects mixed versions.
Countermodels still return UnsupportedEquality, including when earlier
statements are explicit model hypotheses. See proof-certificate.md.
This is the first individual-equality surface fragment, not a
translation of the polymorphic Mathlib Function statements or a
claim about unrestricted Lojban semantics. Function-valued surface terms,
dependent types and symbolic universe parameters remain future work.


### Atomic predicate substitution and certificate replay

For a unary or binary atomic goal, after exact hypothesis matching,
the candidate generator considers explicit atomic hypotheses of the
identical resolved predicate and arity in reverse hypothesis order.
Every argument must be identical or connected by a same-domain
equality path. All argument paths are checked for a candidate before
allocating any witness nodes; disconnected candidates are skipped.
Each changed argument position is transported in turn, holding the
other positions fixed, even when the original arguments repeat.
The result is checked against the independently lowered goal.
Quantified/compound hypotheses, earlier statements, other predicates
and disconnected arguments are not silently accepted. With the
existing cap of 48 hypotheses and at most two arguments, path
preflight makes at most 96 graph searches (each at most 4656
hypothesis scans with bounded membership checks). Arena and kernel
limits remain in force. This is bounded atomic substitution, not
arbitrary rewriting or general function congruence.

The integration suite checks unary and binary substitution in Rust
and Lean. It also exports LPFLP102, verifies the bound certificate
in another process, extracts the exact checked LPCORE02 witness,
renders it using `proof_certificate lean-v2`, and checks it with
the pinned Lean kernel against an independently written expected
type and empty axiom audit. This replay is distinct from the
surface-generated tactic proof.
