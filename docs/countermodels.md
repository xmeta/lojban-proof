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
