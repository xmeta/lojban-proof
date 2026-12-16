# SMT integration: feasibility record (#49, step 1)

Status: research and decision record only. No solver, proof parser or
checker is added by this document, and nothing here changes a verdict.
Acceptance of #49 requires the feasibility of the theory, proof format and
checker to be documented first, and implementation to stop with a recorded
reason where it does not hold. This is that record.

Sources were read on 2026-12-16. Versions below are observations, not pins;
a later implementation step must pin exact releases and hashes as in
[build pins](build-pins.md).

## Candidates

| Component | Observation | Consequence |
|---|---|---|
| cvc5 | Docs list cvc5-1.5.0. `--dump-proofs --proof-format-mode=alethe` prints Alethe proofs. Documented Alethe coverage: equality with uninterpreted functions, linear arithmetic, bit-vectors, parts of strings, with or without quantifiers. Untranslated steps appear as `:rule hole` with a reason in `:args`. Project license BSD 3-Clause; the binary configuration (optional GPL dependencies) must be checked for the exact release. | Usable as an untrusted generator only. A proof containing a `hole` is not a proof. |
| Alethe | Generic SMT proof format (assume / step / anchor, named rules). Rule semantics are specified separately from any solver. | A checker must implement each accepted rule; unknown rules must be rejected. |
| Carcara | Rust Alethe checker and elaborator, Apache-2.0. `carcara check proof.alethe problem.smt2`. Results: `valid`, `invalid`, `holey`. `hole`, unknown rules with `--ignore-unknown-rules`, `lia_generic` and some `all_simplify`/`rare_rewrite` steps make a result `holey`. `--allowed-rules` skips listed rules yet can still report `valid`. No library API is documented on the project page. | Only `valid` without `--ignore-unknown-rules` and without `--allowed-rules` could ever count. Even then it is a third-party trusted component, not our kernel. |
| AletheLF / Eunoia | cvc5 also documents an AletheLF format with its own checker. | Not evaluated further here; same trust questions apply. |

References: [cvc5 Alethe output](https://cvc5.github.io/docs/latest/proofs/output_alethe.html),
[Carcara repository](https://github.com/ufmg-smite/carcara),
[Carcara manual](https://ufmg-smite.github.io/carcara/print.html),
[Alethe extended abstract](https://arxiv.org/pdf/2107.02354),
[cvc5 downloads](https://cvc5.github.io/downloads).

## Finding 1: classical proofs do not reconstruct in our kernel

An SMT `unsat` proof of `¬goal` is a classical refutation. The Rust kernel
and FLP proofs are constructive (implication, Pi, lambda). Peirce's law
`((P → Q) → P) → P` is classically valid, so cvc5 can refute its negation,
but it has no proof in the kernel and FLP-0 correctly reports it undecided.
Therefore an Alethe proof, even fully checked, can never yield
`RUST_VERIFIED` for the existing goal. At most it can support a result that
explicitly depends on a classical axiom (excluded middle or double-negation
elimination), recorded as a postulate in the trust report (#43,
`trust::audit`) and shown as such. Silently importing it would change what
"proved" means in this project.

## Finding 2: the current Typed IR has no SMT theory yet

The shared IR supports implication, universal quantification, Prop and
FLP-1's typed individuals and unary/binary predicates. It has no equality,
numerals, arithmetic or function symbols. So the theories SMT is good at
(EUF with equality, linear arithmetic) have no source-level meaning to
translate yet. The only overlap today:

- FLP-0: propositional implication over P0–P2 (pure SAT);
- FLP-1 without predicate quantifiers: uninterpreted sorts A and B,
  constants, uninterpreted predicates, `∀` over individuals.

FLP-1's `ro bu'a` quantifies over predicates. That is second order and has
no SMT-LIB first-order encoding; it must be rejected, not approximated.
Existentials are not lowered to the shared IR yet either.

## Finding 3: refutations are already covered without a solver

For the overlapping fragment the useful SMT answer is `sat` with a model.
Here, finite search plus the independent model checker (#47, LPBOOL01 and
the LPFOM001 phase in PR 75) already gives checked countermodels, with no
external process. An SMT model would enter through the same checker and
add nothing until the IR has theories the finite search cannot handle
(for example integers).

## Decision

Do not implement solver execution or Alethe import yet. Proceed only when
all of the following hold, each as its own reviewed step:

1. The IR gains a theory with SMT value and a specified meaning in Lojban,
   such as equality of individuals (`du`) or natural-number arithmetic,
   with natural/integer and overflow semantics fixed explicitly.
2. A trust policy for classical results exists: which axiom is recorded,
   how the trust report and UI show it, and that such a result is never
   shown as a kernel proof.
3. A checker plan with rule coverage: either an in-repository checker for
   an explicitly listed set of Alethe rules (resolution, the propositional
   tautology rules, congruence and transitivity for EUF), with every
   other rule, every `hole` and every `holey` outcome rejected; or an
   exactly pinned external checker whose trust is recorded like a
   postulate.
4. The checked proof's assumptions are matched to the SMT-LIB problem
   generated from the IR, and that problem to the independently lowered
   goal, so a proof of a different problem is rejected.

Until then the solver-facing results `unknown`, timeout and resource
limit would have no consumer; they are listed for the future interface:
`unknown`/timeout/limit are never success or falsity, `sat` is only a
candidate for the #47 checker, and `unsat` alone is never `VERIFIED`.

## Negative cases the later implementation must include

Integer/natural confusion, overflow, undefined operations, quantifier scope
swaps, a proof of another problem, deleted or edited steps, unknown rules,
`hole` steps, `holey` checker outcomes, `--ignore-unknown-rules` or
`--allowed-rules` style bypasses, missing proof output, forged models, and
`unknown`/timeout/limit answers.
