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
The model currently uses explicit ordered atom IDs and Boolean values,
not a portable authenticated model artifact. Finite first-order domains,
SMT model integration, and canonical model serialization remain open.
