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
