# Dependent core experiment (#6)

This module checks an ordered sequence of closed transparent definitions.
It is isolated from the M0 checker. No postulates, holes, inductive types,
recursive declarations or arbitrary rewrite rules are available.
The public input is an arena of expressions with backwards edges. Only
declaration roots and their reachable expressions receive typing judgments.
A successful empty environment proves nothing.

## Rules for review

Write G for a well-formed local context and D for the accepted global prefix.
Variables use zero-based de Bruijn indices from the newest binder. Sort 0
means Prop, Sort (i+1) means Type i. Levels are natural numbers with checked
successor. There is no cumulativity.

* Sort i has type Sort (i+1).
* A variable at index k has its binder's original type lifted by k+1.
* A global has its previously checked closed type.
* Given G ⊢ A : Sort i and G,A ⊢ B : Sort j, the product Π A.B
  has sort 0 when j = 0, or max(i,j) otherwise (impredicative Prop).
* Given G ⊢ A : Sort i and G,A ⊢ b : B, λ A.b has type Π A.B.
* Given f whose type reduces to Π A.B and x whose inferred type converts
  to A, f x has type B[x/0].
* A definition extends D only after its declared type has a sort and the
  inferred type of its closed value converts to that declaration in D.

Conversion compares weak head normal forms recursively under binders and
in applications. It uses beta reduction and unfolds prior definitions.
It omits eta and proof irrelevance, so some Lean terms can be rejected.
No general equivalence with Lean is claimed.

## Safety argument and limits

Induct on the accepted prefix, then on successful inference. Weakening
preserves references to older binders by lifting free indices past each
new binder. Substitution below d binders leaves indices below d alone,
replaces d with the argument lifted by d, and decrements larger indices.
Induction on syntax gives capture avoidance and the substitution lemma
for the application rule. Thus beta preserves types. Delta preserves types
by the closed prefix invariant. Congruence over corresponding constructors
and reflexivity at identical nodes in the same context preserve conversion.
Product formation gives sort correctness of inferred lambda types. Universe
successor prevents Type-in-Type. Failure never adds a declaration to the
prefix. These are informal arguments subject to independent review, not a
mechanized consistency proof.

Flat storage avoids recursive destruction. Limits cover input nodes and
declarations, generated nodes, recursive calls, reduction steps and universe
overflow. Exhaustion is inconclusive. Shared nodes are rechecked per scope.

## Reproduce the comparison

Install leanprover/lean4:v4.35.0 with elan, then run
`bash scripts/check-dependent.sh` on Linux. The six definitions in
`tests/dependent/positive.lean` correspond in order to the six prefixes
in `tests/dependent.rs`. The three negative declarations test self-typing,
an invalid implication and a bad function argument. The two encodings are
hand-paired. The Lean definition style linter is disabled only to allow
transparent proof definitions. Each positive declaration must have an
empty axiom report.

The generated matrix checks all 80 combinations of i,j in 0..3 and k in
0..4 for (∀ A : Sort i, ∀ B : Sort j, A → B) : Sort k. The script compares
the exact set of rejected lines and requires type mismatch diagnostics.
Generate the input and Rust verdicts with
`cargo run --locked --example dependent_matrix`.

The kernel permits up to 4096 input nodes and 4096 definitions, 32768
total nodes, 100000 charged steps, and depth counters below 96. The
budgets apply to the whole submitted environment. A declaration can
succeed in isolation and hit a limit in a larger prefix.
