# FLP-0 end-to-end experimental bridge (#18)

This bridge builds on the independently reviewed FLP profile (#12), project license (#16) and implication search (#17). Both local entry points verify the pinned lockfile and notice hashes before compiling.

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

## Verify a user-supplied theorem

```sh
bash experiments/flp0/run-e2e.sh ../proof-peg --verify "lo du'u broda kei cu nibli lo du'u broda kei" > Identity.lean
```

The wrapper releases generated source on stdout only after the Rust checker succeeds and the pinned Lean process exits successfully with exactly the expected axiom-free report across stdout and stderr. Diagnostics go to stderr. Check the final exit code before using the file. The initial Rust status alone does not certify Lean acceptance. Exit 7 indicates timeout or forced kill, 8 a missing toolchain or failed Lean invocation, and 9 an unexpected audit report. The deadline is 120 seconds with a five-second shutdown grace period. The command builds in a temporary directory each time.

## Interactive session

For step-by-step proofs with goals shown in Lojban and mapped to the original
source, see [FLP-0 proof sessions](flp0-session.md).
