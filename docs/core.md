# Experimental implication-only core (M0, not FLP or Lean)

Types A ::= atom(n) | A -> A. Atom IDs name arbitrary propositions. Terms have explicit type annotations; variables are zero-based de Bruijn indices (0 is the innermost binder). Contexts extend on the right.

Rules:
- Hyp: if index i resolves to A in context G, then G |- hyp(i) : A.
- Intro: if G,A |- body : B, then G |- intro(body) : A -> B.
- Apply: if G |- f : A -> B and G |- a : A, then G |- apply(f,a) : B.

A closed theorem is accepted only if the root checks in an empty context at the declared goal. No axioms, arbitrary constants, holes, unsafe rules or classical principles. Structural equality of finite types is implemented by bottom-up interning; input arenas must reference earlier nodes. Proof sharing is rechecked under each actual binder context. Limits are not falsity. Unused nodes are shape-validated but not claimed proved. The implementation is a prototype, not a mechanically verified kernel.

## FLP-0 design proposal (#2)
- Preserve the accepted-language subset of the existing PEG grammar.
- Reference upstream observed main 43f60919872aa704b4def08ad6fba74c49c4a6c0; actual dependency and license verification are #4.
- Require full consumption, intact AST and absence of parser limits; map source spans to typed IR. Reject unknown words, implicit bindings, unsupported grammar, edits/erasures and ambiguous semantics.
- Do not equate classical ganai with constructive implication. Select a dedicated controlled construction after parsing positive and negative examples. Explicit declarations, proposition names and proof commands need a specification before implementation.
- Lean reference backend generates only from typed structured IR, tracks axioms, rejects holes and distinguishes limits. Pin Lean version and compare exact formal statements and proofs.
- This document does not freeze a surface syntax. No Lojban source is accepted yet; #2/#4/#5 remain open.

## Generated reference and mutation checks (#23)

Run `cargo test --locked --test reference` and `python scripts/check-mutations.py`.
The generated family uses 1–48 extra binders, four assignments of distinct
atoms, a duplicate type representation and two uses of a shared application.
The baseline checks 192 valid proofs and 768 invalid variants against the
structural interpreter. Each mutant is compiled separately from a temporary
source copy. The test must fail specifically at the predicted disagreement.
A compilation error, timeout, unexpected panic or missing test fails the run.

| Mutation | Witness | Effect |
| --- | --- | --- |
| Compare type IDs directly | valid alias | False rejection |
| Skip binder type check | wrong local | False acceptance |
| Count locals oldest first | valid binding | False rejection |
| Skip argument domain check | wrong domain | False acceptance |
| Skip application result check | wrong codomain | False acceptance |

All five were detected at depth parameter 1 with atoms 0, 1, 2.
Each mutant stops on its first witness. This measures sensitivity to
these specific faults and does not establish general soundness.

The same script also removes single premises from the dependent kernel
and the proof search. Each such mutant must fail one named regression test
(`rules_check_domains` in `tests/dependent.rs`, and five search unit tests).

| Mutation | Test | Effect |
| --- | --- | --- |
| Skip binder domain comparison in conversion (Pi, lambda and application heads) | `rules_check_domains` | False acceptance |
| Skip lambda domain sort | `rules_check_domains` | False acceptance |
| Skip product domain sort | `rules_check_domains` | False acceptance |
| No deepening after the full-depth round | `shallow_proof_behind_looping_head` | Missed short proof |
| Report a depth cut as NotFound | `depth_cut_is_limit_not_absence` | Wrong status |
| Skip the full-depth round | `full_depth_round_keeps_depth_first_proofs` | Lost depth-first proof |
| Check assumptions before the depth cut in the full-depth round | `full_depth_round_matches_plain_depth_first_search` | Lost depth-first proof |
| Keep a depth cut inside a proved subgoal | `proved_subgoal_forgets_its_depth_cut` | NotFound reported as Limit |

Proof search (`src/search.rs`) first runs one depth-first round at the full
depth bound (32) with its own work budget (20,000 steps). That round explores
in the same order and with the same work as plain depth-first search: it cuts
on depth before checking assumptions, and forgets a cut inside a subgoal that
a later head proved. It therefore gives the same `Found`, `NotFound` or
`Limit` answer. Only where that answer is `Limit` does iterative deepening
follow from depth 1, with a second, shared budget of the same size, so a
looping head cannot hide a shallower proof. Deepening rounds keep every cut,
so they report `NotFound` only when no goal was cut. The worst-case work is
therefore two budgets. A depth cut that matters or an exhausted budget is
reported as `Limit`, never as `NotFound`.
