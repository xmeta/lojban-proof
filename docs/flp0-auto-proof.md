# FLP-0 end-to-end experimental bridge (#18)

This draft combines the unmerged FLP and search branches for integration testing only. Do not merge it as a substitute for the separate reviews of #12, #16, and #17.

Pipeline: pinned PEG -> validated canonical FLP -> bounded Type arena -> untrusted search -> Rust kernel check -> bounded Lean source -> optional actual Lean check.

The proof CLI prints source only after a successful Rust check and original-goal comparison. Its stderr explicitly says RUST_VERIFIED; LEAN_NOT_RUN. Exit codes: 0 source emitted, 1 input rejection, 2 usage, 3 not found (not a falsity claim), 4 resource limit, 5 internal failure, 6 checker rejection. Lean source is rendered from fixed proposition names and checked proof terms, not pasted user input. Export is capped at 65,536 bytes and depth 128. The script checks Lean exit status and the fixed theorem's exact no-axiom report; an invalid proof must fail with a type mismatch. No proof of completeness or kernel soundness is claimed.

## Reproduce

With already authorized clean parser checkout at bf8760c5fbc25a64a760a59f2cd082e447a7d455 and already installed Lean 4.35.0:

```sh
bash experiments/flp0/run-e2e.sh /path/to/lojban_peg_rs
```

No asset is fetched by the script. Synthetic bridge tests can run in normal CI without these external tools; they are not equivalent to PEG/Lean integration tests. The FLP integration job verifies [parser provenance](peg-dependency.md) hashes and runs the real pipeline including composition and the Lean search corpus. Final integration requires independently approved dependencies, current main, full validation and independent review.

## Inspect the proposition without proof search

```sh
bash experiments/flp0/run-e2e.sh ../proof-peg --explain "lo du'u broda kei cu nibli lo du'u brode kei"
```

This offline command needs the pinned parser and Rust only. Each TSV row contains the original arena ID, a zero-based half-open UTF-8 byte range, the exact source slice, its IR node and the corresponding Lean type expression. IDs refer to occurrences before search interns equivalent types. Children precede their parent and the final row is the entire goal. Canonical FLP rejects tabs and line breaks. No source text is inserted into executable Lean. The status is ELABORATED with proof search and Lean both skipped, even for a provable formula.
