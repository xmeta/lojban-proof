# Roadmap

## Current priority

Make one controlled Lojban claim understandable and independently
checkable from input to result. The first user journey is to prove
P → P, change one word to get P → Q, inspect a checked counterexample,
then see why Peirce's law can remain unresolved. Keep the source mapping
visible and clear obsolete evidence whenever the input changes.

- M6 — Connect the [shared representation](shared-ir.md), dependency
  reporting (#43) and [portable proofs](proof-certificate.md) (#44).
  The next browser milestone is to recheck exported evidence against
  the user's original input in a separate process.
- M7 — Extend the kernel with inductive types (#45) and recursion (#46).
- M8 — Evaluate transfer on the Mathlib corpus (#51). Report unsupported
  cases alongside successes. Keep [Boolean countermodels](countermodels.md)
  distinct from the broader finite-model work (#47).
- M9 — Bring checked goals and local context into Lojban editing (#50).

## Earlier milestones

- M0 (#2, #3): formal profile proposal and a small executable proof checker.
- M1 (#1, #4, #5): v0.1 PEG frontend and Lean 4 reference backend; fixed positive/negative corpus, explicit assumptions, full semantic trace.
- M2 (#6): independent dependent-type kernel, only after formal rules and reference comparison.
- M3 (#7): interactive tactics, equality, natural numbers, induction.
- M4 (#8): incremental proof checking, LSP and offline Wasm.
- M5 (#9): AI proof search, reproducible performance and programming integration.

No schedule commitments. Prefer the low-memory/high-efficiency Pareto frontier; measure peak RSS, time, proof size, correctness and resource-limit behavior on fixed inputs. No optimization can weaken soundness.

Development and PRs: xmeta. Independent review: metasquare-jp. Exact HEAD CI + independent approval before merging; verify main regression before closing acceptance issues.
