# Experimental Lojban-to-Lean vertical slice: `Function.eval_apply`

This is a **single-target prototype**, not a Mathlib conversion success. It
does not change the fixed 17-theorem denominator, does not add an FLP-1 or PEG
grammar rule, and does not run the Rust kernel. The saved result status is
`EXPERIMENTAL_SLICE_KERNEL_CHECKED` and `lojban_conversion` remains `NOT_RUN`.

## Scope and canonical input

The only accepted surface sentence is stored in
[`eval-apply-slice.lojban`](eval-apply-slice.lojban), 105 ASCII bytes:

```text
ro ko'a ro ko'e ro ko'i ro bu'i zo'u lo fancu be ko'a bei ko'e bei ko'i bei lo bu'i cu du lo bu'i be ko'i
```

The pinned `lojban_peg_rs` revision
`bf8760c5fbc25a64a760a59f2cd082e447a7d455` parses this exact sentence as one
complete `LojbanText` document (105/105 bytes, no limit or truncated AST).
The PEG check proves syntax acceptance only; it does not give this sentence
ordinary Lojban semantics.

## Minimal profile `eval-apply-minimal-v0`

The profile is deliberately much smaller than a general Lojban calculus:

- **Binders:** exactly four ordered universal binders
  `ro ko'a ro ko'e ro ko'i ro bu'i zo'u`. Their explicit type table is:
  - `ko'a : Sort u0` (`α`)
  - `ko'e : ko'a -> Sort u1` (`β`)
  - `ko'i : ko'a` (`x`)
  - `bu'i : (x : ko'a) -> ko'e x` (`f`)
- **Terms:** descriptions are interpreted as typed terms:
  - `lo NAME` denotes the bound variable `NAME`;
  - `lo NAME be SUMTI` denotes application of a bound function variable to one
    argument;
  - `lo fancu be A bei B bei C bei D` denotes the fixed global `Function.eval`
    applied to explicit arguments `α β x f`, with the two universe parameters
    `u0, u1` on `Function.eval`;
  - other description shapes, lambda terms, additional constants and more
    than one function argument are rejected.
- **Proposition:** exactly one equality bridi `TERM cu du TERM`, where `du`
  denotes Lean `Eq.{u1}` at the inferred common type `ko'e ko'i = β x`.
  The left term must be `Function.eval α β x f` and the right term must be
  `f x`; any swap, extra token, changed constant or wrong arity fails closed.
- **Proof:** the profile does not contain proof text. The prototype uses one
  fixed candidate, reflexivity (`Eq.refl`) after opening the reconstructed
  binders, and lets the Lean kernel accept or reject it.

The profile lowers to the existing bounded `PolyIR` JSON term representation.
The resulting 983-byte term has SHA-256
`10dca820df31978f44395cb493424b029b0779b1a31ee9e1b0257e466064a1a6`, which
also equals the reference `PolyIR` encoding of `Function.eval_apply`'s
elaborated type at the pinned Mathlib revision.

## What the prototype checks

`EvalApplySlice.lean` reads the lowered term from a file, decodes it against
the pinned Mathlib environment with the two original universe parameters,
checks definitional equality with the original elaborated type, and submits
fresh declarations to Lean's kernel for:

- the reconstructed type with the reflexivity proof;
- the original exact type with the same proof.

It requires empty axiom reports and checks the visible dependency graph for a
forbidden reference to `Function.eval_apply`. The target's proof is not
imported or reused. The fresh proof term uses only `Eq.refl` and `Function.eval`
after opening binders.

Observed local run on WSL2 with pinned Lean 4.35.0 and the prepared cached
Mathlib v4.35.0 checkout:

| Field | Value |
|---|---|
| PEG parse | complete, 105/105 bytes |
| PolyIR JSON bytes | 983 |
| Universe parameters | 2 |
| Exact IR match with original type | true |
| Visible nodes of fresh theorem | 4 |
| Axioms | none |
| Status | `EXPERIMENTAL_SLICE_KERNEL_CHECKED` |
| `lojban_conversion` | `NOT_RUN` |

No Mathlib source, cache payload or third-party expression is copied.

## Known gaps to a real conversion

1. **The profile is ad hoc and single-target.** `lo ... be ...` is here given
   term-application semantics, `fancu` is a fixed surface word for
   `Function.eval`, and `du` is extended from individuals to arbitrary typed
   terms. This is not a reviewed general Lojban semantic rule.
2. **The PEG grammar and FLP-1 elaborator are not extended.** The pinned PEG
   accepts the syntax, but lowering uses a separate bounded profile parser.
   `experiments/flp1/src/ir.rs` only has `Individual(A/B)` and
   `Predicate(domains)` types; it has no `Sort`, universe levels, Pi,
   dependent functions or function terms. `elab.rs` only binds
   `Individual`/`Predicate` names and `du` only compares individuals. The
   canonical sentence would be rejected by current FLP-1 elaboration.
3. **Universe polymorphism is fixed to two opaque parameters.** The profile
   cannot declare arbitrary universe levels, level expressions, or universe
   parameter names, and no universe algebra is generalized here.
4. **Implicit arguments and type elaboration are absent.** The surface lists
   the four elaborated arguments explicitly. Implicit binders, instance
   binders, coercions, typeclass search, metavariables and general
   elaboration remain unsupported; the binder table is hardcoded.
5. **The proof is a fixed tactic, not translated proof content.** Only
   `Eq.refl` is tried. There is no general proof-term syntax in the surface,
   no induction/elimination/recursion, and no Rust verification or dual check.
6. **No semantic-preservation theorem or broad negative suite exists.** The
   prototype has Python parser/lowering rejection tests and kernel checks for
   this one target only. Structures, typeclasses, projections, inductives,
   Nat/Int, recursion and AddConstMap remain completely outside the slice.
7. **No conversion ledger update.** The total remains Lojban conversions
   NOT_RUN 0/17, fixed denominator 17 and goal 12. This prototype must not be
   counted as a converted theorem.

## Reproduce

From the repository root on Linux/WSL with the pinned Mathlib checkout and a
clean pinned `lojban_peg_rs` checkout:

```sh
python3 -B experiments/mathlib/run_eval_apply_slice.py \
  --peg /path/to/pinned/lojban_peg_rs \
  /path/to/mathlib4 \
  target/eval-apply-slice-new
```

Use a new output directory. Without `--peg`, the Lean slice can run but the
recorded `peg_parse` status is `NOT_RUN`. Python-only checks:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover \
  -s experiments/mathlib -p 'test_eval_apply_slice.py'
```
