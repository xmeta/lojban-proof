#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 0 ]]; then
    echo 'usage: check-lean-search.sh' >&2
    exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/.."
toolchain=leanprover/lean4:v4.35.0
elan toolchain list | grep -Fx "$toolchain" >/dev/null
timeout 120s elan run "$toolchain" lean --version
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cargo run --locked --offline --quiet --example lean_search_cases > "$tmp/Search.lean"
cat "$tmp/Search.lean"
timeout 120s elan run "$toolchain" lean "$tmp/Search.lean" | tee "$tmp/lean.log"
for theorem in identity constant composition backtracking higherOrder; do
    grep -Fx "'$theorem' does not depend on any axioms" "$tmp/lean.log"
done
test "$(grep -Fc 'does not depend on any axioms' "$tmp/lean.log")" = 5
# This tests rejection of a specific invalid proof, not unprovability.
printf 'theorem bad (P0 P1 : Prop) : P0 -> P1 := fun h => h\n' > "$tmp/Bad.lean"
status=0
timeout 120s elan run "$toolchain" lean "$tmp/Bad.lean" > "$tmp/bad.log" 2>&1 || status=$?
test "$status" = 1
grep -i 'type mismatch' "$tmp/bad.log"
