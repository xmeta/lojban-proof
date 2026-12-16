# Checked finite countermodels, phase 1 (#47)

The supported fragment is FLP-0's propositional atoms and implication,
not arbitrary dependent types, first-order quantifiers or finite
domains. For a classical Boolean assignment an implication is false
exactly when its antecedent is true and consequent false. A classical
countermodel is also a sound witness against derivability in the
intuitionistic implicational fragment, since classical valuations are
one-world Kripke models. The converse is false (e.g. Peirce's law).

The source goal is lowered to the shared IR with explicit Prop binders
and checked to have type Prop. This does not prove it. Search enumerates
Boolean assignments using a bottom-up evaluation of the original Type
arena. An independent checker evaluates the proposed assignment against
the shared IR, tracking the de Bruijn shifts introduced by implications.
The expected goal comes from the caller. Missing, repeated, reordered
or unknown parameter assignments are rejected. A mismatch between
search and checker is an error, never a countermodel.

The only logical refutation result is REFUTED_WITH_MODEL. Complete
Boolean enumeration with no witness yields NO_COUNTERMODEL_WITHIN_BOUND,
not PROVED. Incomplete enumeration, over 16 parameters, or resource
exhaustion yields LIMIT. Malformed goals are rejected. No proof-search
failure is automatically interpreted as refutation.

Run:

```sh
cargo test --locked --offline --test countermodel
bash experiments/flp0/run-e2e.sh /path/to/pinned/peg --countermodel "lo du'u broda kei cu nibli lo du'u brode kei"
```

The second command reports a checked assignment P0=true, P1=false,
P2=false (the third parameter is unused). The same parsed statement
can still be passed to the unchanged proof mode; results remain separate.
## LPBOOL01: portable checked Boolean assignments

The native FLP-0 runner exports and independently rechecks a deterministic
binary countermodel, using the source-derived shared IR as the expected goal:

```sh
formula="lo du'u broda kei cu nibli lo du'u brode kei"
bash experiments/flp0/run-e2e.sh /path/to/pinned/peg --countermodel-artifact "$formula" > model.lpb
bash experiments/flp0/run-e2e.sh /path/to/pinned/peg --check-countermodel "$formula" < model.lpb
sha256sum model.lpb
```

The Rust API additionally accepts up to 16 explicit assumptions in the
same ordered atom environment. Search checks all assumptions true and goal
false; the independent evaluator repeats this against the lowered IR.
No proof search runs on artifact verification. An assignment refuting
two different propositions cannot be substituted as an artifact for the
other proposition, even if both would be false under that assignment.

Binary layout: magic LPBOOL01, u32 atom count and assumption count,
ordered u32 atom IDs, each assumption arena followed by the goal arena.
Each arena has u32 node count, u32 root, then node records of one tag byte
and two u32 fields (Sort(0)=0/0/0, Var=1/index/0, Pi=3/domain/body).
All integers are little-endian. Finally one byte (0 or 1) per atom.
The verifier reconstructs the expected prefix from independently supplied
checked goals, compares exact bytes, and evaluates the submitted assignment.
It never dereferences indices supplied by the artifact.
Limit: 63 atom IDs, 16 assumptions, 4096 total nodes, 37331 bytes.
Search remains limited to 16 atoms and its existing work budget.
No model within a complete bound returns NO_COUNTERMODEL_WITHIN_BOUND,
not a proof; binary export in that case emits no artifact.

This is not a general finite-domain model checker, a publisher signature,
or an IR hash embedded in the artifact. A separately trusted SHA-256
identifies exact bytes, while the logical checker establishes the witness.
Finite first-order domains, SMT integration, and the shared versioned
artifact manifest remain open.

## Phase 2: finite first-order models (LPFOM001)

`lojban_proof::finite_model` evaluates closed shared-IR goals of the shape
FLP-1 lowers to: a prefix of model parameters, then a body. Parameters are
finite nonempty domains (`Sort 1`, size 1–8), elements of those domains,
unary or binary relations into `Prop` (at most 64 cells) and propositions.
The body may use implication, universal quantification over elements,
propositions and relations of the given domains, proposition variables
and relation atoms. Quantifying over all domains, lambdas, globals,
existentials (not yet lowered to the shared IR) and anything else are
`UNSUPPORTED` rather than approximated.

Interpretation is standard and classical: `Prop` is {false, true}, each
domain is a finite nonempty set, and a relation is a set of tuples.
Lean's logic and the Rust kernel are sound for such set models, so a goal
that is false in one is not derivable. Requiring nonempty domains only
restricts the search; an empty domain is never reported. The converse
does not hold: no model up to the bound is `NO_COUNTERMODEL_WITHIN_BOUND`,
never a proof, and e.g. Peirce's law has no countermodel at all.

`verify` checks the caller's expected goal with the dependent kernel
(it must be a closed proposition), then checks that every reachable node
of the prefix and body is in the supported fragment, independently of any
value, and only then evaluates the submitted model directly. Evaluation
short-circuits (a false antecedent, the first false instance), so without
the separate fragment check an unsupported subterm in an unvisited branch
could go unnoticed. `find` only enumerates candidates in a fixed order (domain sizes
from 1, then each parameter's values from the smallest) and reports the
first one `verify` accepts, re-evaluated from scratch. A parameter that
neither the body nor the type of a later used parameter mentions cannot
change the goal's value, so search fixes it to its smallest value rather
than enumerating it. Exceeding the work budget is `LIMIT`.

Binary layout (little-endian): magic `LPFOM001`, u32 node count, u32 root,
goal node records (tag byte and two u32: Sort=0/level/0, Var=1/index/0,
Pi=3/domain/body, App=5/function/argument), u32 parameter count, then per
parameter a tag byte (0 domain size, 1 element, 2 relation cells with bit
`x·|B|+y`, 3 truth) and a u64 value. The verifier rebuilds the goal bytes
from its own independently lowered goal and requires an exact match, so a
model cannot be moved to another goal IR. Limit 37,460 bytes.

LPFOM001 identifies the goal IR only. FLP-1 lowers parameters by ordinal,
so renaming a declaration (ko'e to ko'i in both source and environment) or
reordering environment rows can give the same IR, and the same model would
refute it. The FLP-1 runner therefore wraps the model in an LPFLP1M1
envelope, analogous to LPFLP101: magic, four u32 fields (environment
length, source length, model length, zero-based statement index), exact
environment bytes, exact source bytes, then LPFOM001. The checker requires
the receiver's own environment, source and index to match these bytes
exactly before evaluating the model.

The FLP-1 runner adds three modes. Domain sizes 1–3 are searched.

```sh
printf "ko'a\t-\tA\nko'e\t-\tA\nko'i\t-\tB\nprami\t-\tA,B\n" > env.tsv
source="lo du'u ko'a cu prami ko'i kei cu nibli lo du'u ko'e cu prami ko'i kei"
bash experiments/flp1/run.sh /path/to/pinned/peg countermodel env.tsv 0 "$source"
bash experiments/flp1/run.sh /path/to/pinned/peg countermodel-artifact env.tsv 0 "$source" > model.lpm
bash experiments/flp1/run.sh /path/to/pinned/peg check-countermodel env.tsv 0 "$source" < model.lpm
```

The first prints `REFUTED_WITH_MODEL` and each domain size and parameter
(elements as 0-based indices, relations as their true tuples): here
A has two elements, ko'a and ko'e differ and prami holds only for
(ko'a, ko'i). The check reports `COUNTERMODEL_VERIFIED; RUST_MODEL_CHECKED;
LEAN_NOT_RUN` without searching. The integration suite checks that a
different source, environment or statement (including a pure rename,
reordered environment rows and the same document at another index),
truncation, trailing data and a value change that makes the goal true are
rejected (exit 3, `COUNTERMODEL_REJECTED`). These are tested examples, not
a claim that every changed byte is detected: an edited artifact that still
encodes a valid countermodel of the same goal is accepted, because it is
one. No model exits 6 from the artifact mode, `UNSUPPORTED` and `LIMIT`
exit 3 and 4. Neither LPFOM001 nor LPFLP1M1 authenticates a sender;
compare a separately trusted SHA-256 for exact identity.

Search and verification bounds differ on purpose: the CLI searches domain
sizes 1–3, while the verifier accepts any domain size from 1 to 8 (and at
most 64 relation cells). A countermodel with larger domains found by other
means is still checked, but this CLI never reports
`NO_COUNTERMODEL_WITHIN_BOUND` for sizes above 3.

### Explicit hypotheses

A document never asserts its own statements. The opt-in modes
`countermodel-assuming`, `countermodel-assuming-artifact` and
`check-countermodel-assuming` treat statements 0..INDEX-1 as explicit
hypotheses of statement INDEX: the goal becomes `s0 → s1 → … → sINDEX`
over the same parameters, so a model refutes it exactly when every earlier
statement is true and the selected one is false. Reports add
`ASSUMING<TAB>0..INDEX`. The envelope uses magic `LPFLP1H1` with the
LPFLP1M1 layout; an artifact from one mode is rejected by the other.

```sh
src="ko'a cu blanu .i ko'e cu blanu"
bash experiments/flp1/run.sh /path/to/pinned/peg countermodel-assuming env.tsv 1 "$src"
```

Here the model makes blanu true of ko'a and false of ko'e (two elements),
whereas plain `countermodel` for statement 1 ignores statement 0.

The textual report of `countermodel-assuming` adds the `ASSUMING` line
whether or not a model is found, so `NO_COUNTERMODEL_WITHIN_BOUND` always
says which statements were assumed. `check-countermodel-assuming` prints a
report only after the artifact verifies, and that report carries the line
too. The binary artifact and error diagnostics do not carry it; the
artifact binds the mode through its magic instead.
That answer is not a proof, and with assumptions it can also mean the
assumptions themselves have no model: `ro bu'a zo'u ko'a cu bu'a` (every
predicate, the empty one included, holds of ko'a) is false in every model,
so any later statement then has no countermodel. Index 0 assumes nothing
and gives the plain model. The integration suite checks, for several
hypotheses and for quantified and relational statements, that the recheck
of each exported artifact prints exactly the model report of the search.

Still open for #47: existentials and other connectives once the shared IR
lowers them, hypotheses other than earlier statements, a browser view, and
the shared versioned manifest of #44.
