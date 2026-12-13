#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 && ( $# != 3 || "$2" != --explain ) ]]; then
    echo 'usage: run-e2e.sh /path/to/authorized/lojban_peg_rs [--explain FORMULA]' >&2
    exit 2
fi
upstream=$(realpath "$1")
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
test "$(git -C "$upstream" rev-parse HEAD)" = bf8760c5fbc25a64a760a59f2cd082e447a7d455
test -z "$(git -C "$upstream" status --porcelain)"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cargo build --manifest-path "$upstream/Cargo.toml" --target-dir "$tmp/peg" --release --offline --locked --lib
cargo build --manifest-path "$root/Cargo.toml" --target-dir "$tmp/core" --release --offline --locked --lib
peg="$tmp/peg/release/liblojban_peg_rs.rlib"
core="$tmp/core/release/liblojban_proof.rlib"
rustc --edition=2021 -D warnings --extern "lojban_peg_rs=$peg" --extern "lojban_proof=$core" "$here/src/prove_main.rs" -o "$tmp/flp0-prove"
if [[ $# == 3 ]]; then
    "$tmp/flp0-prove" --explain "$3"
    exit 0
fi
toolchain=leanprover/lean4:v4.35.0
elan toolchain list | grep -Fx "$toolchain" >/dev/null
timeout 120s elan run "$toolchain" lean --version
# An unprovable-in-empty-context atom implication still has a source map.
"$tmp/flp0-prove" --explain "lo du'u broda kei cu nibli lo du'u brode kei" > "$tmp/map" 2> "$tmp/status"
test "$(cat "$tmp/status")" = 'ELABORATED; PROOF_NOT_RUN'
cat > "$tmp/expected" <<'TSV'
id	bytes	source	ir	lean
0	8..13	broda	Atom(0)	P0
1	35..40	brode	Atom(1)	P1
2	0..44	lo du'u broda kei cu nibli lo du'u brode kei	Arrow(0, 1)	(P0 -> P1)
TSV
diff -u "$tmp/expected" "$tmp/map"
cat "$tmp/map"
positive() {
    local name=$1 source=$2 expected=$3
    "$tmp/flp0-prove" "$source" > "$tmp/$name.lean" 2> "$tmp/$name.status"
    test "$(cat "$tmp/$name.status")" = 'RUST_VERIFIED; LEAN_NOT_RUN'
    grep -F " : $expected := " "$tmp/$name.lean"
    timeout 120s elan run "$toolchain" lean "$tmp/$name.lean" | tee "$tmp/$name.log"
    test "$(cat "$tmp/$name.log")" = "'flpTheorem' does not depend on any axioms"
    printf 'LEAN_VERIFIED: %s\n' "$name"
}
negative() {
    local source=$1 code=$2 diagnostic=$3 status=0
    "$tmp/flp0-prove" "$source" > "$tmp/rejected.out" 2> "$tmp/rejected.err" || status=$?
    test "$status" = "$code"
    test ! -s "$tmp/rejected.out"
    test "$(cat "$tmp/rejected.err")" = "$diagnostic"
    printf 'REJECTED_AS_EXPECTED: %s\n' "$diagnostic"
}
positive Identity "lo du'u broda kei cu nibli lo du'u broda kei" '(P0 -> P0)'
positive Constant "lo du'u broda kei cu nibli lo du'u lo du'u brode kei cu nibli lo du'u broda kei kei" '(P0 -> (P1 -> P0))'
imp() { printf "lo du'u %s kei cu nibli lo du'u %s kei" "$1" "$2"; }
positive Composition "$(imp "$(imp brode brodi)" "$(imp "$(imp broda brode)" "$(imp broda brodi)")")" '((P1 -> P2) -> ((P0 -> P1) -> (P0 -> P2)))'
negative "lo du'u broda kei cu nibli lo du'u brode kei" 3 NOT_FOUND
negative "ganai broda gi broda" 1 'INPUT_REJECTED: Profile'
negative "$(printf '%4097s' '')" 4 LIMIT
# Explicit invalid proof: fail specifically with type mismatch, not timeout.
printf 'theorem bad (P0 P1 : Prop) : P0 -> P1 := fun h => h\n' > "$tmp/Bad.lean"
status=0
timeout 120s elan run "$toolchain" lean "$tmp/Bad.lean" > "$tmp/bad.log" 2>&1 || status=$?
test "$status" = 1
grep -i 'type mismatch' "$tmp/bad.log"
