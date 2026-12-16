# Interactive proofs with Lean 4.35.0

Use Python 3.10 or newer and install the reference toolchain with
`elan toolchain install leanprover/lean4:v4.35.0`. Run from the repository root.

```sh
python3 interactive/proof.py start '( P -> Q ) -> P -> Q'
```

Enter one line at a time. The first two commands introduce assumptions.
Applying the first reduces the goal from Q to P. The second assumption
then supplies the required proof.

```text
intro h0
intro h1
apply h0
exact h1
```

The session shows Lean's current context and remaining goals after each
accepted step. Use `undo` to remove a step, `show` to display a replay
transcript, or `quit` to leave with the goal open. A rejected tactic leaves
the last valid prefix intact. When the proof closes, copy the lines between
`Replay:` and `VERIFIED` into a UTF-8 file. The first line is the proposition,
followed by one tactic per line.

## Replayable library

```sh
python3 interactive/proof.py replay interactive/proofs/compose.proof
python3 interactive/proof.py replay interactive/proofs/congruence.proof
python3 interactive/proof.py replay interactive/proofs/zero_add.proof
python3 -B -m unittest discover -v -s interactive
```

The last proof establishes 0 + n = n by induction. After `induction n`,
`rfl` closes the zero case. In the successor case `name_step` names the
predecessor j and the induction hypothesis ih. Rewriting with Nat.add_succ
and ih reduces the goal to reflexivity.

## Input and trust boundary

This is a separate structured proof notation. FLP source and the Rust
implication checker are unchanged. Separate every token with spaces,
including parentheses. The parser introduces parameters P, Q, R of type
Prop and m, n, k of type Nat as needed. Numerals range from 0 to 9999.
Operators in decreasing precedence are *, +, natural equality = and
right-associative implication ->. Group with parentheses.

Use `intro h0` through `intro h15`, `exact NAME`, `apply NAME`, `rewrite NAME`,
`rewrite_back NAME`, `rfl`, `induction n` (also m or k), and `name_step`.
Names are restricted to these hypotheses, ih and the explicit LEMMAS set
in proof.py. Lean resolves scope and checks applicability. The tactic
language has no escape to arbitrary source, imports or axioms.

Each candidate is elaborated from scratch in a fresh Lean invocation,
including all previously accepted steps. Lean's kernel checks the generated
proof term. Exit 0 requires a successful process and exactly the empty
axiom report for sessionProof. Lean's error recovery may synthesize a
placeholder for unsolved goals. That state is OPEN (3), never a saved
theorem. Other failures include rejection (1), invalid command or input
(2), process timeout (4), and missing executable (5). A failed audit cannot
produce success. Inputs are limited to 1024 characters and 128 tokens per
line, parser depth below 32, 64 steps, 100000 Lean heartbeats per command
and 120 seconds per process. This prototype assumes a trusted local Lean
installation. Its replay strategy prioritizes a small trusted interface
and makes no incremental performance claim.

The runner caps combined stdout and stderr at 65536 bytes. Exceeding that
cap, exhausting Lean heartbeats or reaching the process deadline returns
LIMIT (4). On completion, timeout or output overflow the runner stops the
POSIX process group or Windows Job Object. On POSIX, a trusted Python
launcher remains alive as group leader until cleanup. It reports the
checker's actual exit code through a private pipe not inherited by the
checker, including negative signal statuses. This avoids macOS EPERM on
normal exit with a zombie-only group, without suppressing permission
errors. The leader is reaped only after group termination. Descendants
holding the output pipe open are stopped when the checker exits; the
combined output is still bounded and checked before returning success.
Windows uses a gated CPython launcher so that the checker starts
only after job assignment, waits for job termination, and retries transient
source-file sharing violations during cleanup; each wait is capped at five
seconds. This assumes a trusted
toolchain whose processes stay in the group. It is not an OS sandbox.
If an edit hits a limit or Lean becomes unavailable, the previous OPEN
prefix remains available for show, undo or retry. A failure before the
initial goal opens exits immediately. A failed replay never commits a proof.

## Cross-platform CI policy

The normal `Interactive proofs` workflow runs the full Linux interactive
suite (including pinned Lean) and Windows runner tests for every PR and
main push. These checks remain required by the project's integration policy.

The separate `macOS runner compatibility` workflow keeps the existing
macOS 15 runner tests, but runs weekly (Monday 21:17 UTC / Tuesday 06:17 JST),
on manual dispatch, and when a GitHub release is published. Its result
is not an ordinary PR or main regression gate. A release maintainer must
manually dispatch the workflow on the exact release candidate branch or tag
and confirm the tested commit and successful result before publication.
The automatic published-release run is a follow-up check, not a substitute
for this pre-release check. The workflow becomes available for scheduled and
manual execution once present on the default branch.

For changes to process management, particularly `interactive/runner.py`
or its tests, dispatch the compatibility workflow on the relevant branch
and inspect the exact commit's result before integration. Track macOS
failures or cancellations separately from ordinary PR CI; a cancellation
does not establish platform compatibility. Do not remove or weaken the
runner tests to make a check pass.
