# Untrusted proof candidates and measurement (#9)

The host chooses a goal independently of the generator. A model may emit
one prefix term on stdin. For example, from the repository root:

```sh
cargo build --offline --locked --release --example check_candidate
printf 'lam P 0' | target/release/examples/check_candidate 'imp P P'
printf 'lam P 0' | target/release/examples/check_candidate 'imp P Q'
```

The first command using the binary succeeds. The second must reject the
same candidate. Treat only exit 0 with VERIFIED as a certificate check.
Exit 1 rejects a candidate, 2 signals invalid invocation or input encoding
and 4 indicates a limit. There is no tool use or execution of proposed code.

```text
type ::= P | Q | R | imp type type
term ::= index | lam type term | app term term
```

Tokens use ASCII whitespace. Index 0 selects the nearest binder. The
statements and candidates each have a 4096-byte limit. The pure
examples/candidate/core.rs elaborator builds explicitly typed lambda
programs, checks full consumption and submits the original goal and term
to the Rust kernel. Only the CLI performs input and output. Proof terms
represent pure functions under the implication interpretation. No general
effectful language or external inference service is included.

## Linux reproduction

Use GNU time at /usr/bin/time, Python 3, Rust, elan and the pinned
leanprover/lean4:v4.35.0 toolchain. After the release build above run:

```sh
cargo test --locked --example check_candidate
python3 bench/measure.py target/candidates.csv
```

The checked-in candidates.tsv is a fixed set of AI-authored proof examples
and deliberately invalid variants. The tab-separated columns are ID,
expected acceptance, requested proposition, and proposed term. It is a
replay benchmark, not an estimate of any model's generation accuracy.
The script pins the LF-normalized corpus hash. It renders the same
proposition and candidate independently for Lean with fixed identifiers.
Positive cases require exactly the empty axiom report. Negative cases must
fail with a type mismatch. Limits, missing executables and malformed
diagnostics fail the run.

## Observations from raw.csv

WSL2 Ubuntu userspace, Linux 6.18.58.1 x86_64, Ryzen 7 3700X, Rust 1.97.1
release and Lean 4.35.0 (eb6cafb7). Three rounds of ten cases each, fresh
process per case, alternating engine order. Each engine accepted 18/18
positive runs and rejected 12/12 negative runs. No observed false acceptance.

| Engine | Median wall ms | Max peak RSS KiB | Proof bytes | Lexical tokens |
| --- | ---: | ---: | ---: | ---: |
| Rust | 2.274 | 2152 | 432 | 156 |
| Lean | 306.862 | 476160 | 879 | 456 |

The final two columns sum the six valid terms over three rounds. Count
each word, punctuation character, -> or => as one token in the engine's
proof notation, excluding the theorem header. These are lexical tokens,
not a proprietary model tokenizer or billing measure. Wall time includes
launch, GNU time and process I/O. It excludes corpus rendering and builds.
Peak RSS is the maximum reported for a checker process. File caches are
not reset. The first Lean launch took 28.103 seconds and remains in raw.csv.
These timings include different startup and elaboration costs. They do
not isolate kernel speed or establish general superiority.

Only candidates with zero verdict errors are eligible for comparison.
Minimize median wall time, maximum peak RSS, proof bytes and proof tokens.
A candidate is dominated if another is no worse on all four metrics and
strictly better on at least one. Rust is the sole non-dominated checker
in this run and remains the default for this prefix interface. Lean stays
an independent reference. No release gate is weakened by the comparison.

## Library theorem application search

See [fixed search comparison](search-README.md) for the separate baseline/pruned benchmark, raw data and limitations.
