#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
toolchain=leanprover/lean4:v4.35.0
elan toolchain list | grep -Fx "$toolchain" >/dev/null
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cargo build --locked --offline --example proof_certificate
cli="$root/target/debug/examples/proof_certificate"
"$cli" demo > "$tmp/one.lpc"
"$cli" demo > "$tmp/two.lpc"
cmp "$tmp/one.lpc" "$tmp/two.lpc"
"$cli" verify < "$tmp/one.lpc"
"$cli" slice 0 < "$tmp/one.lpc" > "$tmp/slice.lpc"
cmp "$tmp/one.lpc" "$tmp/slice.lpc"
"$cli" verify < "$tmp/slice.lpc"
if "$cli" slice 1 < "$tmp/one.lpc" > "$tmp/rejected.lpc"; then
  echo 'out of range declaration accepted' >&2
  exit 1
fi
test ! -s "$tmp/rejected.lpc"
"$cli" lean < "$tmp/one.lpc" > "$tmp/Proof.lean"
timeout -k 5s 120s elan run "$toolchain" lean "$tmp/Proof.lean" > "$tmp/lean.log" 2>&1
cat "$tmp/lean.log"
cmp "$tmp/lean.log" <(printf "%s\n" "'lp0' does not depend on any axioms")
# The independently written expected type must be accepted by Lean,
# not merely the generated theorem's internally chosen type.
printf '\nexample (P : Prop) : P → P := lp0 P\n' >> "$tmp/Proof.lean"
timeout -k 5s 120s elan run "$toolchain" lean "$tmp/Proof.lean" > "$tmp/lean.log" 2>&1
cmp "$tmp/lean.log" <(printf "%s\n" "'lp0' does not depend on any axioms")
printf '\000' >> "$tmp/two.lpc"
if "$cli" verify < "$tmp/two.lpc"; then
  echo 'trailing byte accepted' >&2
  exit 1
fi
echo 'PASS certificate round trip, expected Lean type, axiom audit and mutation rejection'
