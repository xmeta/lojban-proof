# Lojban-native FLP-0 proof sessions (#50, phase 1)

A native, offline, interactive session for FLP-0 implication goals. The proposition is
read from canonical FLP-0 Lojban with the pinned parser and profile, the
same elaboration as the proof CLI. Every goal and hypothesis is an
occurrence of a subformula of that source, so the session shows it as
canonical FLP-0 Lojban, in P-notation and with its exact original byte
range and text. Tactics build a candidate only. `PROVED` is printed only
after the Rust kernel checks the assembled proof term against the goal
lowered from the source. Lean is not run.

```sh
src="lo du'u broda kei cu nibli lo du'u broda kei"
printf 'intro h0\nexact h0\n' | bash experiments/flp0/run-e2e.sh /path/to/pinned/peg --session "$src"
```

The session is incremental: the initial goal is written and flushed before
any input is read, and each command line gets its full response, ending in
`READY`, before the next line is read. A client can therefore keep stdin
open, wait for `READY`, and choose the next tactic from the state it sees.
End of input ends the session and sets the exit status. Piping a whole
script, as above, replays it.

## Commands

One command per line on standard input, words separated by one space.
This is an explicit command language, not Lojban, and has no abbreviations.

| Command | Meaning |
|---|---|
| `intro hN` | The focused goal must be an implication (nibli) A → B. Adds hypothesis hN : A and focuses B. N is 0–15, written without leading zeros; a name already in scope is rejected (no shadowing). |
| `exact NAME` | Closes the focused goal with a hypothesis of exactly that structural type. |
| `apply NAME` | NAME : A → G where G is the focused goal. Replaces the goal by A (single premise, as in the offline editor). |
| `undo` | Drops the last accepted tactic, including the one that finished a proof. |
| `redo` | Restores the most recently undone tactic. Restoring a finished proof checks it with the Rust kernel again; no earlier result is reused. Any newly accepted tactic discards the undone steps, so `redo` only ever restores an exact earlier prefix. |
| `show` | Prints the accepted tactics as a replay script. |
| `save` | Prints `SAVED` and then a saved session record (below) for the accepted prefix. Nothing is written to disk. |

A rejected command changes nothing, so the last accepted prefix is
always what is kept. A rejected tactic is followed by the unchanged
state. `nothing to undo`, `nothing to redo` and `no open goal` print only
the `REJECTED` line. Feeding the
`show` output back as input replays the proof. Commands after the proof
is complete are rejected (`no open goal`).

## Output

Tab-separated, one record per line:

- `ELABORATED`, then the initial state, then `READY`.
- `> COMMAND` echoes each command, followed by `ACCEPTED`, `REJECTED<TAB>reason`,
  `UNDONE`, `REDONE`, `REPLAY`, `SAVED` and its record or `PROVED<TAB>RUST_VERIFIED; LEAN_NOT_RUN`, the new or
  unchanged state where there is one, and `READY`. In the echo, `\` is
  written `\\` and control characters (tab included) as `\u{hex}`, so an
  echo is always one record. Rejection reasons that quote input (an unknown
  hypothesis name) are escaped the same way. A line that is not UTF-8 is echoed as `> U+FFFD`
  and rejected.
- `OPEN<TAB>n` with, per open goal (focused first), `hyp<TAB>goal<TAB>name<TAB>…`
  lines in scope order and one `goal<TAB>goal<TAB>…` line. Each carries the
  P-notation, the canonical Lojban rendering, `start..end` (UTF-8 bytes,
  half-open) and the original source text of that occurrence.
- A blank line gets only `READY`. A trailing CR is ignored, so CRLF input
  works.

Budgets: at most 256 input lines (blank lines count), each at most 256
bytes without its newline; at most 16 hypotheses; at most 1 MiB of output.
Exceeding the line count or line length prints `LIMIT<TAB>command limit` or
`LIMIT<TAB>line limit` instead of a response and ends the session. A limit
is never a success, even if a proof was completed earlier. The undo and redo
histories together hold at most one state per accepted line, so they are
bounded by the line budget.

Exit status at end of input: 0 only for a kernel-verified proof that is
still in place when input ends; a proof restored by `redo` is checked
again (`PROVED; RUST_VERIFIED; LEAN_NOT_RUN` on stderr), 3
if the proof is still open (`OPEN; NOT_PROVED`, not a claim of falsity), 1
for rejected source, 4 for any limit (`LIMIT`).

`experiments/flp0/session-v1.txt` is the fixed transcript for composition
used by the integration suite, including rejected tactics and an undo. The
suite also drives the binary as a client with stdin held open, checks the
256/257 line boundary (exit 0 then exit 4 after a completed proof) and
the rejection paths.

## Saving and resuming

`save` prints a record of the accepted prefix, ending in `end`:

```text
LPSESSION	v1
source	lo du'u broda kei cu nibli lo du'u broda kei
step	intro h0
end
```

Copy the lines after `SAVED` through `end` into a file and resume:

```sh
printf 'exact h0\n' | bash experiments/flp0/run-e2e.sh /path/to/pinned/peg --resume saved.lps
```

The record is plain text: one header, one `source` line, zero or more
`step` lines and `end`, each ending in LF, nothing after `end`, at most
1 MiB, no empty field, no control characters in a field, at most 256
steps of at most 256 bytes each. It carries no
proof, verdict or hash and is not trusted: `--resume` parses and
elaborates the source again with the pinned parser and profile, then
replays each step as if typed, so the transcript shows every step's
response. Every step must be an `intro`, `exact` or `apply` that is
accepted again; a completed proof is checked by the Rust kernel again.
If any step is rejected the session shows nothing and exits 1
(`SESSION_REJECTED: step N does not replay`); a malformed record also
exits 1 and an unreadable file exits 5. The source line is checked like a
command-line formula: source that no longer elaborates exits 1 with
`INPUT_REJECTED`, and source over the profile's 4096-byte limit exits 4
with `LIMIT`. After replay the session
continues on standard input with the same commands and exit statuses.
Replayed steps count towards the 256-line budget. The record identifies
its goal only by the source text it contains; it does not authenticate
who saved it.

## Not yet

This phase covers FLP-0 only. Still open for #50: FLP-1 goals with
quantifiers and references (through the shared Typed IR), the browser and
language-server UI, hover and
dependency inspection, and Lean execution of the same script.
