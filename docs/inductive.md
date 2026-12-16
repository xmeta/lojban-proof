# Flat inductive signatures (#45, first step)

The Rust API `inductive::signature` checks the **type** proposed for a
dependent eliminator. It grants no elimination principle. In particular,
a function of that type need not exist for arbitrary carriers. No global
constant, axiom, reduction rule or new certificate tag is installed.

The parameters and a single carrier X are in Type (Sort 1). Constructors
are ordered by position. Their result is always X. Each field is either
an entire parameter or exactly X at the current parameters. This enforces
direct strict positivity by construction. Negative fields such as
(X → A), nested functors, function fields, indices, nonuniform recursion
and mutual blocks cannot be expressed. Up to eight parameters, one to
sixteen constructors and up to eight fields each are admitted, subject
to the existing kernel budgets. A limit gives no verdict.

After binding parameters, X and constructors, bind M : X → Type. Each
constructor c takes one case with all original fields in order, then
one hypothesis M x for each recursive field x in order. Its conclusion
is M (c fields). The final result is (x : X) → M x. For example the
successor case takes n : X and M n and returns M (succ n).

The builder converts levels to de Bruijn indices at each occurrence.
The dependent kernel checks that the whole telescope has type Sort 2.
Run `cargo test --locked --test inductive` for independent shape fixtures.
`scripts/check-dependent.sh` also sends the six checked types through
certificate canonicalization and Lean 4.35.0, checking their axiom reports.
This compares type formation only. Actual constructor introduction,
eliminator computation, disjointness and injectivity remain open.

## Constructor values and symbolic case selection

`Signature::values` validates one arena against that signature. A local
context lists the type parameter of each rigid local. Each constructor
tag is its zero-based declaration position. Every field must match its
declared parameter or refer to an earlier constructor in the same arena.
All nodes are checked, including unreachable ones. Each arena and local
context has at most 4096 entries.

`Values::same` compares finite constructor trees without expanding shared
subtrees. The key is the tag and ordered argument vector, with child IDs
replaced by their equivalence classes. Distinct locals remain distinct.
This is structural equality, not an equality theorem in the dependent core.

`Values::case` gives a symbolic reduction step. For a binary node with
fields left, label and right it selects the node branch, passes all three
fields, then requests recursive results at left and right in that order.
Repeated child occurrences receive separate argument slots. The method
does not execute a branch, accept a recursive program or check a motive
application. No new computation rule is installed in kernel conversion.

## Dependent elimination of concrete values

`Signature::eliminate` validates all input nodes and specializes the
eliminator to a selected finite constructor tree. It abstracts over the
parameters, carrier, constructors, motive, cases and rigid locals. The
result has type M applied to the reconstructed tree. The value applies
each selected case to the fields and then the results for its children.
A backward edge always decreases the node index. Each reachable node
is built once in ascending order, including when a child occurs twice.
Arena and kernel limits remain inconclusive.

The ordinary Pi/Lam/App kernel checks this closed declaration. The Lean
comparison additionally rechecks one such declaration per family as lp1
alongside the signature lp0. The comparison covers the generated terms.
It does not add native inductives to conversion or derive an eliminator
for arbitrary elements of an abstract carrier.
