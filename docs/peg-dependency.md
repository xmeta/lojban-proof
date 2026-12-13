# FLP parser build input

Use [xmeta/lojban_peg_rs](https://github.com/xmeta/lojban_peg_rs/tree/bf8760c5fbc25a64a760a59f2cd082e447a7d455) 1.1.0 at the revision recommended in [upstream #38](https://github.com/xmeta/lojban_peg_rs/issues/38). This supersedes the initial candidate 43f60919. Keep the two Cargo.lock files separate. Build the parser with its own lockfile and link its rlib only for the experiment.

```sh
git clone --no-checkout https://github.com/xmeta/lojban_peg_rs.git ../proof-peg
git -C ../proof-peg checkout --detach bf8760c5fbc25a64a760a59f2cd082e447a7d455
(cd ../proof-peg && sha256sum -c -) < experiments/flp0/peg.sha256
elan toolchain install leanprover/lean4:v4.35.0
bash experiments/flp0/run.sh ../proof-peg --lean
```

The parser includes generated code from the ilmentufa camxes grammar. Upstream compared revision 778ea138f7d150121ca722db7536ce3b123943ac and documents that the original import revision is unknown. Preserve the parser contributors’ MIT LICENSE and the complete THIRD_PARTY_NOTICES.md (including grammar and Playground notices) alongside any distributed linked binaries or source. The workflow publishes neither. The project license is tracked separately in PR #16. No third-party material is relicensed here.
