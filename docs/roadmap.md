# Roadmap

- M0 (#2, #3): formal profile proposal and a small executable proof checker.
- M1 (#1, #4, #5): v0.1 PEG frontend and Lean 4 reference backend; fixed positive/negative corpus, explicit assumptions, full semantic trace.
- M2 (#6): independent dependent-type kernel, only after formal rules and reference comparison.
- M3 (#7): interactive tactics, equality, natural numbers, induction.
- M4 (#8): incremental proof checking, LSP and offline Wasm.
- M5 (#9): AI proof search, reproducible performance and programming integration.

No schedule commitments. Prefer the low-memory/high-efficiency Pareto frontier; measure peak RSS, time, proof size, correctness and resource-limit behavior on fixed inputs. No optimization can weaken soundness.

Development and PRs: xmeta. Independent review: metasquare-jp. Exact HEAD CI + independent approval before merging; verify main regression before closing acceptance issues.
