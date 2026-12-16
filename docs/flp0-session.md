# Lojban-native FLP-0 proof sessions (#50, phase 1)

A native, offline session for FLP-0 implication goals. The proposition is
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

## Commands

One command per line on standard input, words separated by one space.
This is an explicit command language, not Lojban, and has no abbreviations.

| Command | Meaning |
|---|---|
| `intro hN` | The focused goal must be an implication (nibli) A → B. Adds hypothesis hN : A and focuses B. N is 0–15, written without leading zeros; a name already in scope is rejected (no shadowing). |
| `exact NAME` | Closes the focused goal with a hypothesis of exactly that structural type. |
| `apply NAME` | NAME : A → G where G is the focused goal. Replaces the goal by A (single premise, as in the offline editor). |
| `undo` | Drops the last accepted tactic, including the one that finished a proof. |
| `show` | Prints the accepted tactics as a replay script. |

A rejected command changes nothing and is followed by the unchanged
state, so the last accepted prefix is always what is kept. Feeding the
`show` output back as input replays the proof. Commands after the proof
is complete are rejected (`no open goal`).

## Output

Tab-separated, one record per line:

- `ELABORATED`, then the initial state.
- `> COMMAND` echoes each command, followed by `ACCEPTED`, `REJECTED<TAB>reason`,
  `UNDONE`, `REPLAY` or `PROVED<TAB>RUST_VERIFIED; LEAN_NOT_RUN`.
- `OPEN<TAB>n` with, per open goal (focused first), `hyp<TAB>goal<TAB>name<TAB>…`
  lines in scope order and one `goal<TAB>goal<TAB>…` line. Each carries the
  P-notation, the canonical Lojban rendering, `start..end` (UTF-8 bytes,
  half-open) and the original source text of that occurrence.
- `LIMIT<TAB>command limit` after 256 command lines.

Exit status: 0 only for a kernel-verified proof (`PROVED; RUST_VERIFIED;
LEAN_NOT_RUN` on stderr), 3 if the proof is still open (`OPEN; NOT_PROVED`,
not a claim of falsity), 1 for rejected source, 4 for limits. Input is at
most 64 KiB; at most 16 hypotheses.

`experiments/flp0/session-v1.txt` is the fixed transcript for composition
used by the integration suite, including rejected tactics and an undo.

## Not yet

This phase covers FLP-0 only. Still open for #50: FLP-1 goals with
quantifiers and references (through the shared Typed IR), the browser and
language-server UI, saved sessions beyond the replay script, hover and
dependency inspection, and Lean execution of the same script.
