# Offline implication editor

Use Node 22+ and Rust with the wasm32-unknown-unknown standard library
installed. From the repository root, run

```sh
rustup target add wasm32-unknown-unknown
node editor/build.mjs
node editor/check.mjs editor/sample.lp
node --test editor/test.mjs
node editor/lsp.mjs
```

The last command is a stdio language server. Configure an LSP client with
the absolute path to editor/lsp.mjs and Node as the executable. It supports
full document synchronization and pull diagnostics. Use UTF-8 for files.
It negotiates UTF-8 positions when offered, otherwise UTF-16. Each URI
has a separate worker and environment. A change invalidates outstanding
requests. Cancellation terminates the worker and the next pull checks cold.
The server accepts up to 16 open documents, 1 MiB per JSON message.

## Checked fragment

A line declares a closed implication theorem. See sample.lp. Names start
with a lowercase ASCII letter and may continue with lowercase letters,
digits and underscores. Names of the form h followed by digits are reserved.
Use P, Q, R, parentheses and right-associative ->. Separate tactics with
semicolons. The interactive fragment supports intro h0 through intro h15,
exact NAME and single-premise apply NAME. NAME selects the nearest local
or an earlier accepted declaration. Lines starting with # are comments.
An incomplete goal produces a diagnostic. The command-line checker exits
nonzero for an empty document or any error, even if other lines were valid.

This notation covers the implication subset of the Lean session tactics
in #7. It uses the Rust core offline and does not load Lean, the full
natural-number library or the Lojban parser. The editor constructs a typed
certificate including referenced closed proofs. Only the Rust checker
decides acceptance. The JS frontend controls parsing and goal selection.
No axioms can be introduced. The Wasm module uses an integer-only interface
and imports nothing. The native test harness receives the same arena rows.

## Incremental behavior

The dependency graph is acyclic by source order. A cache hit requires exact
source text and identical objects for every referenced accepted declaration
in the new prefix. Any changed dependency therefore invalidates transitive
users. Rejected declarations never enter the cache. The scope key includes
the environment, checker version and axiom configuration. An axiom list
changes the key but grants no additional rules. No cache is persisted
across processes or checker instances. Each update builds a replacement
map before committing. A cancelled update publishes nothing.

Documents are limited to 65536 UTF-8 bytes and 512 lines. Each declaration
allows 2048 UTF-16 units, 96 tactics and a formula depth below 64.
The Rust arena and proof budgets still apply. The parity test checks
native and Wasm verdicts including mutated certificates and exhaustion.
It does not establish equivalence for arbitrary inputs.

## Playground reuse investigation

At xmeta/lojban_peg_rs revision bf8760c5fbc25a64a760a59f2cd082e447a7d455,
scripts/build_playground.py embeds a parser, CSS and a Blob Worker into
HTML. web/playground.html replaces workers on cancellation. We use the
same isolation pattern with Node worker threads. That parser ABI produces
grammar events and cannot check typed proof arenas. No upstream assets
are copied. A browser UI would need a separate worker transport.

## Optional dependent-kernel recheck

```sh
node editor/build.mjs
node editor/check.mjs --shared editor/sample.lp
```

The shared mode uses a fresh document and reports `kernel: "m0+shared-pi"`.
Each compiled implication witness passes the M0 check inside the adapter,
then its translated type and proof must pass the dependent checker in an
empty global environment. Atom IDs are sorted and deduplicated across
the whole submitted type arena. Prior theorem uses are inlined by the
editor. They do not become trusted globals or preserve library identities.

A shared limit produces a diagnostic even if M0 alone would accept.
There is no fallback when the Wasm export is absent. The original CLI,
LSP and browser retain their default checker. Rebuild the Wasm module
before using the option. This path covers the offline implication tactic
language. It does not translate the separate Lean interactive sessions.
