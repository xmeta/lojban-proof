# Dependent core experiment (#6)

This module checks an ordered sequence of closed transparent definitions
and, through a separate entry point, explicit postulates (#61).
It is isolated from the M0 checker. No holes, inductive types,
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
* Given G ⊢ a : A and G ⊢ b : B, with A and B convertible and A
  having a sort, Eq(a,b) has sort 0.
* Given G ⊢ a : A with A having a sort, Refl(a) has type Eq(a,a).
* A definition extends D only after its declared type has a sort and the
  inferred type of its closed value converts to that declaration in D.

Conversion compares weak head normal forms recursively under binders and
in applications and the corresponding Eq/Refl/Transport operands. None of
these constructors introduces a binder. It uses beta reduction, unfolds
prior definitions, and reduces transport over reflexivity.
It omits eta and proof irrelevance, so some Lean terms can be rejected.
No general equivalence with Lean is claimed. Equality is homogeneous and
its common type is inferred, not caller-asserted. A restricted
endpoint-dependent equality eliminator is available (below).
Full proof-dependent J, proof irrelevance, a general congruence proof
constructor and function extensionality are not added. Equality formation,
reflexivity and transport use the existing charged inference, sort and
conversion calls; limits are still inconclusive.
These rules are a conservative fragment of Lean Eq, subject to review.

Native equality can be serialized with the explicit LPCORE02 format. The old
LPCORE01 certificate and LPMOD001 module formats retain their exact
tags; reachable equality in a certificate and any equality in a
module or external library query is refused, not encoded as another
constructor. Finite model checking remains restricted to its previous
fragment. Trust audit and removal traverse and remap both Eq operands
and the Refl child; even a syntactically referenced postulate erased
by beta reduction remains in the dependency report. Existing formats
can still ignore unused well-formed nodes according to their original
canonicalization contracts. Downstream exhaustive Expr matches need
to account for the two new constructors.

## Explicit postulates and trust reports (#61, part of #43)

`check_declarations` accepts `Declaration::Postulate { ty }` as well as
definitions. A postulate extends D after its type has a sort; nothing
else is checked, so it is an unproved assumption. Its global has the
declared type and is a neutral head: weak head normalization stops at it
and it converts only to itself. `check` and `check_classified` accept
definitions only and keep their earlier meaning.

`trust::audit` runs the kernel first and then classifies each accepted
declaration. A postulate whose type has sort 0 is an axiom, any other
postulate a parameter; a definition whose type has sort 0 is a theorem,
any other a definition. For each declaration it lists the prior
declarations referenced in its type or value, their transitive closure
and the postulates in that closure. Pi and lambda binders are local and
are never reported as global assumptions. `is_closed` holds only for a
definition or theorem with no postulate in its closure; it does not
forbid using axioms, it reports them. `verify_claim` recomputes the
report and rejects any supplied report that differs, including an empty
one.

`Global` references are positional ordinals, not stable names.
`affected_by` is the recheck set after a declaration's type or value is
changed in place, with every ordinal unchanged. It is not a removal set:
deleting an earlier declaration without remapping can make an unchanged
later declaration state a different proposition and still check.
`removal_affected` adds every later declaration that refers to a shifted
ordinal. `remove` deletes a declaration with its transitive dependents,
rewrites each reference to the kept declaration's new ordinal, keeps only
reachable nodes and checks and audits the result from an empty
environment; kept declarations state the same propositions. Stable IDs,
content hashes and provenance remain open in #43.

All entries of a report together store at most `MAX_ENTRIES` (2^20)
ordinals, so a long chain of definitions cannot make the quadratic
transitive lists unbounded. Reaching the budget is inconclusive. LPCORE01 certificates still contain definitions only.

`tests/dependent/axioms.lean` pairs with `tests/trust.rs`: Lean's
`#print axioms` lists exactly the reported postulates for each theorem.
Lean counts the parameter `A : Prop` as an axiom too.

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

See [named trust reports](../experiments/trust/README.md) for the experimental stable-ID CLI and dependency hashes.

### Endpoint-dependent equality transport

The in-memory constructor `Transport(m, b, p)` implements the restricted
elimination rule:

- `p : Eq(a,c)` after weak-head normalization of its inferred type;
- `m : Π x:A. Sort i`, where the domain agrees with the independently
  inferred types of both endpoints, and the codomain weak-head normalizes
  to a concrete Sort under the binder;
- `b : m a` (checked by definitional conversion);
- result type `m c`.

Both family applications must themselves have a sort. Endpoints come from
the checked equality proof, not independent user annotations. The motive
depends on the endpoint only, not the equality proof. This is the transport
fragment of J, not full proof-dependent elimination. Weak-head reduction
returns the base only if the equality proof weak-head normalizes to Refl;
neutral/opaque proofs do not reduce even if the endpoints coincide.
Congruence compares all three operands and lift/substitution traverse each
at the same cutoff. All calls use the existing fuel, depth and storage
budgets. The typing and reduction argument is the usual restricted Eq.rec
rule: if p reduces to Refl, its endpoints are definitionally equal, hence
m applied to either endpoint is convertible. This is an informal argument
and hand-paired comparison, not a mechanized soundness proof.

Trust traversal/removal includes all three children, irrespective of
reduction. LPCORE02 supports transport. Legacy certificate, module, external-query
and finite model formats still reject reachable transport (modules/queries reject any
transport node). No new legacy tag or full J rule is introduced.
FLP-1 synthesizes native witnesses for symmetry and transitivity using
the bounded hypothesis graph described in flp-1.md. Tests in `tests/equality_transport.rs` construct those
witnesses directly and test negative cases, beta/delta and opaque proofs.


## Experimental symbolic universe checking

The separate `universe::check(params, levels, nodes, defs)` API checks
definitions under every assignment of up to six shared universe
parameters. It uses the existing dependent kernel with symbolic sort
operations: Sort u has type Sort (succ u); Pi formation uses
imax(domain sort, codomain sort); homogeneous Eq has sort zero.
Term conversion, including beta/delta and Transport reduction, is
unchanged except for semantic comparison of Sort levels.
The result classifies the sort of each declaration's type as
AlwaysProp (always zero), AlwaysType (always positive), or Varies.
Varies must not be treated as a theorem. No postulate input is
accepted. Global references share the same parameter assignment;
per-declaration universe quantification/instantiation and
universe inference are not implemented.

### Level equality

The level DAG supports zero, parameter, successor, max and imax.
For every zero/nonzero pattern of the parameters (at most 64),
replace zero parameters with zero; positive parameters are arbitrary
integers at least one. In that region a level is a maximum of
one nonnegative constant and at most one shifted occurrence of each
positive parameter. Successor increments each offset, max merges
offsets pointwise, and imax is zero exactly when its second operand
is zero in that region, otherwise max. Drop a constant when a
positive term already dominates it at its minimum value. Two normal
forms agree on the region exactly when the remaining offsets and
canonical constant agree: independently increasing one parameter
distinguishes unequal offsets or absence; setting every positive
parameter to one distinguishes unequal nondominated constants.
Consequently comparing all region forms is an exact comparison
for this level algebra over arbitrary nonnegative integers, not a
finite sample of numeric universe values. This is the mathematical
argument for the normalizer, not a mechanized proof of the whole
checker or Lean equivalence.

Input levels are backward DAG references, at most 4096 entries.
The internal level table is capped at 8192 forms (each at most 64
pieces with six offsets); arithmetic uses checked u32 offsets.
The term arena, recursion and fuel retain their existing caps.
Limit is inconclusive. The separate public symbolic Expr type
prevents interpreting a level index as a concrete sort in the
old checker. Internally, validated input sorts map to private
level IDs and the concrete and symbolic modes never share a kernel
instance. Existing concrete API, certificate/library wire formats,
trust audit, and FLP-1 grammar remain unchanged. The symbolic API
does not export persistent proof artifacts or a Lean renderer.

Tests include 4224 generated level comparisons against an independent
concrete evaluator on 1156 assignments per DAG, identities of max
and imax, a distinction that requires a value above 128,
malformed/unused level input and boundary cases, polymorphic identity,
reflexivity, same-assignment globals and transport between two
arbitrary universes. The pinned Lean comparison checks five
positive definitions (empty axiom reports) and four negative type
mismatches. These are local regression/differential tests, not a
claim of general translation or proof of kernel soundness.


### Explicit declaration-local universe instantiation

The separate `polymorphic::check(program)` API adds ordered, local
universe parameters to each definition. Each declaration has its own
level and expression DAGs. `Global(g, args)` denotes a strictly
earlier declaration with exactly its declared number of ordered
universe arguments, each a level in the caller's local DAG.
It is not a term-level application and does not infer arguments.
No postulates, forward/recursive references, universe metavariables,
cumulativity or proof certificates are introduced.

For each declaration in original order, build a fresh expanded
environment under its own arbitrary parameters. Recursively substitute
caller levels for the callee's parameters in every level node (including
max, imax and succ), remap all local child IDs, and replace each global
reference with the ordinal of an instantiated definition. A memo keyed
by original declaration ordinal and structural level IDs shares
identical instantiations in that expansion. A definition is appended
only after all its instantiated dependencies. Neither a previously
successful specialization nor syntactic memoization is a proof:
the entire expanded environment is checked by `universe::check`
under the root's arbitrary assignment. Every original declaration is
also checked universally in its own parameter scope, even when unused;
a concrete specialization cannot hide a non-universal definition.
Classification is that of the root's type across all assignments.

The specialization argument is structural substitution of level
expressions in a closed, prior-only declaration DAG; this preserves
the meaning of zero/succ/max/imax and does not change term binder
indices. The subsequent kernel checks type and value from scratch.
This is a conservative bounded implementation strategy, not a
mechanized proof of kernel equivalence or full Lean elaboration.
No persistent symbolic format or FLP surface syntax is added.

Limits: at most 64 declarations, six parameters per declaration,
4096 input term nodes and 4096 level nodes across the program.
Per root: 256 specialized instances (including root), depth below
32, 65,536 expansion steps, 4096 expanded term/level nodes each,
then the existing symbolic kernel budgets. Level DAGs are structurally
interned; term nodes are not globally interned. All input level
and term child references are validated including unused nodes.
Unused well-formed terms need not have a type (same arena contract as
the concrete checker); unused global references still expand their
definitions and check level arity/scope. Exceeding any bound returns
Limit, never a false proof. Repeated expansions may cost more than
a native polymorphic environment; no performance improvement is
claimed.

The paired regression covers identity at Prop, successor, max and
imax; nested/reordered arguments; two different instances within
one declaration; a manually constructed dependent evaluation
function and its reflexive evaluation equation. The latter matches
the mathematical shape needed for Mathlib Function.eval_apply but
is not a conversion of that declaration and adds no #51 conversion
credit. Incorrect universe arguments and specialization-only
definitions are rejected. Tests also check invalid unused references,
exact instance/depth caps and memo reuse.
