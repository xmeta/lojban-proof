# Experimental Lojban-to-Lean vertical slice: `Function.const_def`

This is a **single-target prototype**, not a Mathlib conversion success. It
extends the earlier `Function.eval_apply` slice by one bounded surface form:
a lambda abstraction. It does not change the fixed 17-theorem denominator,
does not add an FLP-1 or PEG grammar rule, and does not run the Rust kernel.
The saved result status is `EXPERIMENTAL_SLICE_KERNEL_CHECKED` and
`lojban_conversion` remains `NOT_RUN`.

## Scope and canonical input

The only accepted surface sentence is stored in
[`const-def-slice.lojban`](const-def-slice.lojban), 92 ASCII bytes:

```text
ro ko'a ro ko'e ro bu'i zo'u lo ka ce'u bu'i kei cu du lo fancu be ko'e bei ko'a bei lo bu'i
```

The pinned `lojban_peg_rs` revision
`bf8760c5fbc25a64a760a59f2cd082e447a7d455` parses this exact sentence as one
complete `LojbanText` document (92/92 bytes, no limit or truncated AST).
The PEG check proves syntax acceptance only; it does not give this sentence
ordinary Lojban semantics.

## Difference from the `eval_apply` profile

The reference type of `Function.const_def` is:

```text
∀ {α : Sort u0} {β : Sort u1} {y : β}, (fun _ : α ↦ y) = Function.const β α y
```

The earlier `eval-apply-minimal-v0` profile had no lambda term and no
`Function.const` constant. Its surface admitted only:

- a fixed four-binder table `α β x f`, and
- a left side that applies `Function.eval` to explicit arguments.

For `const_def`, the left side is a **lambda term**, not an application.
The profile `const-def-minimal-v0` therefore makes these minimal changes:

- **Three binders instead of four:** `ko'a : Sort u0` (`α`),
  `ko'e : Sort u1` (`β`), `bu'i : ko'e` (`y : β`).
- **Lambda surface form:** `lo ka ce'u NAME kei` denotes
  `fun (_ : α) ↦ NAME`, where `NAME` must be one of the fixed binders and
  the domain is fixed to `ko'a` (`α`). The explicit `kei` closes `ka`.
  Other `ka` shapes, missing `kei`, or a free `ce'u` are rejected.
- **Constant shape:** `lo fancu be A bei B bei C` denotes partial application
  of the fixed global `Function.const` to explicit arguments `β, α, y`
  (three arguments, not the four of `eval_apply`). The two universe
  parameters are `u1, u0` in that order. The word `fancu` is again an ad hoc
  fixed surface token; it is not a general Lojban word for `const`.
- **Proposition shape:** `du` denotes `Eq.{imax u0 u1}` at type `α → β`.
  The left side must be the lambda `fun _ : α ↦ y`; the right side must be
  the `const` application to `β, α, y`.

The lowering output is the existing bounded `PolyIR` JSON representation.
It has 788 bytes and SHA-256
`00a2d4342c64a302529cef8ccd6e78a92bf9d756fb93df2228570d42256df428`, which
matches the reference `PolyIR` encoding of the elaborated
`Function.const_def` type at the pinned Mathlib revision. The lowerer adds
only two term nodes absent from the earlier slice: `lam` for the left side
and `global constFn` for the right side. `PolyIR.lean` itself is unchanged.

## What the prototype checks

`ConstDefSlice.lean` reads the lowered term from a file, decodes it against
the pinned Mathlib environment with the two original universe parameters,
checks definitional equality with the original elaborated type, and submits
fresh declarations to Lean's kernel for:

- the reconstructed type with the reflexivity proof;
- the original exact type with the same proof.

It requires empty axiom reports and checks the visible dependency graph for a
forbidden reference to `Function.const_def`. The target's proof is not
imported or reused. The fresh proof term uses only `Eq.refl` after opening
binders. This checks only that the reconstructed type is accepted and matches
the original type; it does not verify meaning preservation, translation
correctness or a general Lojban semantics.

Observed local run on WSL2 with pinned Lean 4.35.0 and the prepared cached
Mathlib v4.35.0 checkout:

| Field | Value |
|---|---|
| PEG parse | complete, 92/92 bytes |
| PolyIR JSON bytes | 788 |
| Universe parameters | 2 |
| Exact IR match with original type | true |
| Visible nodes of fresh theorem | 4 |
| Axioms | none |
| Status | `EXPERIMENTAL_SLICE_KERNEL_CHECKED` |
| `lojban_conversion` | `NOT_RUN` |

No Mathlib source, cache payload or third-party expression is copied.

## Known gaps to a real conversion

1. **The lambda surface is ad hoc and single-target.** `lo ka ce'u NAME kei`
   is here given a fixed lambda domain and term semantics, without a reviewed
   general Lojban rule. `fancu` is overloaded as a fixed surface token for
   `Function.const`; it is not a general constant mapping.
2. **The PEG grammar and FLP-1 elaborator are not extended.** The pinned PEG
   accepts this syntax, but lowering uses a separate bounded profile parser.
   The canonical sentence would still be rejected by current FLP-1
   elaboration.
3. **Universe polymorphism is fixed to two opaque parameters.** No general
   universe declaration, level expression or universe algebra is added.
4. **Implicit arguments and type elaboration are absent.** The surface lists
   all elaborated arguments explicitly; binder types are hardcoded.
5. **The proof is a fixed tactic, not translated proof content.** Only
   `Eq.refl` is tried. There is no general proof-term syntax, no
   induction/elimination/recursion, and no Rust verification or dual check.
6. **No semantic-preservation theorem or broad negative suite exists.** The
   prototype has Python parser/lowering rejection tests and kernel checks for
   this one target only.
7. **No conversion ledger update.** The total remains Lojban conversions
   NOT_RUN 0/17, fixed denominator 17 and goal 12. This prototype must not be
   counted as a converted theorem.

## Reproduce

From the repository root on Linux/WSL with the pinned Mathlib checkout and a
clean pinned `lojban_peg_rs` checkout:

```sh
python3 -B experiments/mathlib/run_const_def_slice.py \
  --peg /path/to/pinned/lojban_peg_rs \
  /path/to/mathlib4 \
  target/const-def-slice-new
```

Use a new output directory. Without `--peg`, the Lean slice can run but the
recorded `peg_parse` status is `NOT_RUN`. Python-only checks:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover \
  -s experiments/mathlib -p 'test_const_def_slice.py'
```
