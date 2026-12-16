# SMT integration: feasibility record (#49, step 1)

Status: research and decision record only. No solver, proof parser or
checker is added by this document, and nothing here changes a verdict.
Acceptance of #49 requires the feasibility of the theory, proof format and
checker to be documented first, and implementation to stop with a recorded
reason where it does not hold. This is that record.

Sources were read on 2026-12-16. Versions below are observations, not pins
(cvc5 1.5.0 docs, SMT-LIB 2.7 as of its 2026-03-27 release; Carcara has no
release number on the pages read, so a commit must be pinned);
a later implementation step must pin exact releases and hashes as in
[build pins](build-pins.md).

## Candidates

| Component | Observation | Consequence |
|---|---|---|
| cvc5 | Docs list cvc5-1.5.0. `--dump-proofs --proof-format-mode=alethe` prints Alethe proofs. Documented Alethe coverage: equality with uninterpreted functions, linear arithmetic, bit-vectors, parts of strings, with or without quantifiers. Untranslated steps appear as `:rule hole` with a reason in `:args`. Project license BSD 3-Clause; the binary configuration (optional GPL dependencies) must be checked for the exact release. | Usable as an untrusted generator only. A proof containing a `hole` is not a proof. |
| Alethe | Generic SMT proof format (assume / step / anchor, named rules). Rule semantics are specified separately from any solver. | A checker must implement each accepted rule; unknown rules must be rejected. |
| Carcara | Rust Alethe checker and elaborator, Apache-2.0. `carcara check proof.alethe problem.smt2`. Results: `valid`, `invalid`, `holey`. `hole`, unknown rules with `--ignore-unknown-rules`, `lia_generic` and some `all_simplify`/`rare_rewrite` steps make a result `holey`. `--allowed-rules` skips listed rules yet can still report `valid`. No library API is documented on the project page. | Only `valid` without `--ignore-unknown-rules` and without `--allowed-rules` could ever count. The checking page confirms both: `--allowed-rules` skips the listed rules without counting them as holes, so the result can still be `valid`; `--ignore-unknown-rules` skips unknown rules and the result is `holey`. Even a clean `valid` is a third-party trusted component, not our kernel. |
| AletheLF / Eunoia | cvc5 also documents an AletheLF format with its own checker. | Not evaluated further here; same trust questions apply. |

References: [cvc5 Alethe output](https://cvc5.github.io/docs/latest/proofs/output_alethe.html),
[Carcara repository](https://github.com/ufmg-smite/carcara),
[Carcara manual](https://ufmg-smite.github.io/carcara/print.html),
[Carcara checking](https://ufmg-smite.github.io/carcara/checking.html),
[Alethe extended abstract](https://arxiv.org/pdf/2107.02354),
[cvc5 downloads](https://cvc5.github.io/downloads).

## Finding 1: four separate questions, not one

A solver proof bears on our verdicts only through four distinct checks,
and each must be reported on its own:

1. *Solver certificate validity*: an Alethe proof of `unsat` for the
   generated SMT-LIB problem is accepted by a checker (for example Carcara
   `valid`, without bypass options). This says the problem is classically
   unsatisfiable, and is only as trustworthy as that checker.
2. *Constructive reconstruction*: a kernel proof term of the original goal
   is built from it, without new postulates. Classical validity does not
   imply constructivity: Peirce's law `((P → Q) → P) → P` is classically
   valid, so a solver can refute its negation, but it has no constructive
   proof and FLP-0 correctly leaves it undecided. It does not follow that
   every solver proof needs a classical axiom: for `P → P` a refutation of
   the negation corresponds to a constructive proof, and a checked
   reconstruction of the original goal would be `RUST_VERIFIED` like any
   other kernel proof. Whether a given proof reconstructs is decided by the
   kernel check of the reconstructed term, never by the solver.
3. *Axiom-bearing kernel proof*: where reconstruction needs excluded middle
   or double-negation elimination, the result is a kernel proof that uses
   that axiom as an explicit postulate. It is distinguished by the trust
   report (#43, `trust::audit`) and shown with the axiom it depends on,
   not relabelled as an axiom-free proof.
4. *External checker trust*: if (1) is used without (2) or (3), the result
   rests on the external checker's soundness and on the translation from
   the goal to the SMT-LIB problem, and must say so. The solver that
   generated the proof is not trusted: a sound, complete check of the
   certificate makes the generator's correctness irrelevant. Such a result
   must not be shown as `RUST_VERIFIED`.

Silently presenting (1) or (3) as (2) would change what "proved" means in
this project. That is the policy constraint; it is not a claim that SMT
proofs can never yield kernel proofs.

## Finding 2: what the current IR can be translated to

The shared IR supports implication, universal quantification, Prop and
FLP-1's typed individuals and unary/binary predicates. It has no equality,
numerals, arithmetic or function symbols, so the theories with the most
solver value (EUF with equality, linear arithmetic) have no source-level
meaning to translate yet. Direct first-order overlap today:

- FLP-0: propositional implication over P0–P2 (pure SAT);
- FLP-1 without predicate quantifiers: uninterpreted sorts A and B,
  constants, uninterpreted predicates, `∀` over individuals.

FLP-1's `ro bu'a` quantifies over predicates. Ordinary first-order
uninterpreted predicate symbols do not express that directly. That is a
statement about the plain first-order translation, not an impossibility
result: SMT-LIB 2.7 adds a theory of maps modelling higher-order functions
(HO-Core, announced 2025-02-05 on the SMT-LIB news page; application
operator `@` since 2025-04-09), and over finite domains predicates can also
be encoded as finite relations (as LPFOM001 already does). Any such
translation must be chosen and bounded explicitly, with its semantic
preservation stated as unverified until proved, and with the solver and
checker support for those constructs (including Alethe rules for them)
recorded per release. No benchmark has been run and no formal limit is
claimed here; this is current implementation policy. Existentials are not
lowered to the shared IR yet either.

References: [SMT-LIB news](https://smt-lib.org/news.shtml),
[HO-Core theory](https://smt-lib.org/theories-HO-Core.shtml).

## Finding 3: where a solver could help refutations

For the overlapping fragment the useful solver answer is `sat` with a model.
Finite search plus the independent model checker (#47: LPBOOL01, and the
LPFOM001 artifact merged in PR 75) already gives checked countermodels for
domains up to the search bound, without an external process. That search
is bounded by domain size and work, so a solver could still be useful as a
candidate generator, for example for larger domains or for goals where
enumeration hits its limit. Any model it proposes enters through the same
checker; a model outside the checker's bounds (size 1–8, parameter and
cell limits) is not accepted until the checker supports it. PR 75 is one
phase of #47; it does not mean #47 is accepted.

## Decision

Do not implement solver execution or Alethe import yet. This is a
scheduling and trust decision based on the findings above, not a claim
that integration is impossible. Proceed only when all of the following
hold, each as its own reviewed step:

1. The IR gains a theory with SMT value and a specified meaning in Lojban,
   such as equality of individuals (`du`) or natural-number arithmetic,
   with natural/integer and overflow semantics fixed explicitly; or a
   bounded translation of the existing fragment (for example predicate
   quantification over finite relations, or HO-Core maps) is specified,
   with its semantic preservation and solver/checker support recorded.
2. A trust policy separating the four results of Finding 1 exists: which
   axiom is recorded, how the trust report and UI show an axiom-bearing
   kernel proof, and that a checker-only result is never shown as
   `RUST_VERIFIED`.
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
