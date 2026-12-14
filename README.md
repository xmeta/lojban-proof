# Lojban Proof

[Open the browser demo](https://xmeta.github.io/lojban-proof/) · [Build and test the Wasm playground](web/README.md)

Experimental Lean-like proof assistant with a controlled Lojban surface language, reusing [lojban_peg_rs](https://github.com/xmeta/lojban_peg_rs).

M0 prototype: a Rust checker for explicitly typed, closed implicational proofs. The separate [FLP-0 experiment](docs/flp0-auto-proof.md) parses a restricted Lojban profile, searches for proofs and checks them with Rust and Lean. See [interactive sessions](interactive/README.md) for tactic proofs.

```sh
cargo test --locked
cargo run --locked -- demo
```

The demo checks P -> P using an explicit proof term, not a hard-coded success result. See [core specification](docs/core.md), [roadmap](docs/roadmap.md), and [v0.1 tracking issue](https://github.com/xmeta/lojban-proof/issues/1).

Development: xmeta. Independent review: metasquare-jp. No self-approval; integration requires exact-head CI and independent review.

Rust 1.100.1 is pinned in `rust-toolchain.toml`; CI uses that exact release,
including child processes in temporary directories and the pinned PEG checkout.
For local cross-directory build scripts, run from the repository root using
`rustup run 1.100.1` (for example, `rustup run 1.100.1 python3 scripts/check-mutations.py`).
Install the Wasm target when needed with `rustup target add --toolchain 1.100.1 wasm32-unknown-unknown`.
GitHub Actions references are pinned to the full commit IDs used in the successful
main CI at 067afc1. This does not pin the hosted runner image, system packages or
all non-Rust toolchain components. See [build pins](docs/build-pins.md).

The separate [dependent core experiment](docs/dependent-core.md) checks
closed definitions with Pi, lambda, application and a hierarchy of sorts.
It is not used by the implication demo.

[Shared IR phase 1](docs/shared-ir.md) reuses that representation for
checked implication witnesses and the FLP-1 Rust proof path.

The opt-in [FLP-1 experiment](docs/flp-1.md) explores typed, deterministic
references, indexed pro-bridi and quantifiers. It does not change FLP-0.

## License

Project-owned code and documentation: [MIT](LICENSE). Third-party assets retain their respective terms; this license does not relicense upstream grammar, parser, or dependencies. See #11.
