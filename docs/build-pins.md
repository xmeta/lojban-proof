# Build input pins (#40 item 4)

Rust 1.100.1 (rustc commit `20ddd0171`, Cargo 1.100.1) is the version
observed in successful main proof-check run 49224352382 at `067afc1`.
The named release is pinned locally and in every Rust-using CI workflow.
CI installs that release explicitly before compilation, and exports
`RUSTUP_TOOLCHAIN` to keep native, Wasm, PEG and mutation subprocesses on
the same version even outside the repository directory.

Action commit pins reproduce the versions observed in successful main
browser run 49224352435, verified against the respective upstream commit APIs:

| Action | Commit |
|---|---|
| actions/checkout | `11d5960a326750d5838078e36cf38b85af677262` |
| actions/setup-node | `49933ea5288caeca8642d1e84afbd3f7d6820020` |
| actions/upload-artifact | `ea165f8d65b6e75b540449e92b4886f43607fa02` |

These pins cover repository-owned workflows, not GitHub-managed Pages
workflows. Keep the Rust pin, CI environment and documented versions in
sync during updates, and review upstream action changes before changing
the immutable references. Pin updates require normal exact-HEAD CI and
independent review. Hosted runner images, system packages, Node major
version selection and transitive browser dependencies remain separate
reproducibility concerns; this change is not a hermetic build claim.
