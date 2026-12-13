#!/usr/bin/env bash
set -euo pipefail
if [[ $# -lt 1 || $# -gt 2 || ( $# -eq 2 && "$2" != --lean ) ]]; then
    echo 'usage: run.sh /path/to/lojban_peg_rs [--lean]' >&2
    exit 2
fi
upstream=$(realpath "${1:?usage: run.sh /path/to/lojban_peg_rs}")
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
test "$(git -C "$upstream" rev-parse HEAD)" = bf8760c5fbc25a64a760a59f2cd082e447a7d455
test -z "$(git -C "$upstream" status --porcelain)"
(cd "$upstream" && sha256sum --check --status -) < "$here/peg.sha256"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
# All compilation output stays in the temporary directory.
cargo build --manifest-path "$upstream/Cargo.toml" --target-dir "$tmp/target" --release --offline --locked --lib
rlib="$tmp/target/release/liblojban_peg_rs.rlib"
test -f "$rlib"
rustc --edition=2021 --test -D warnings --extern "lojban_peg_rs=$rlib" "$here/src/main.rs" -o "$tmp/flp0-tests"
"$tmp/flp0-tests"
rustc --edition=2021 -D warnings --extern "lojban_peg_rs=$rlib" "$here/src/main.rs" -o "$tmp/flp0"
"$tmp/flp0" "lo du'u broda kei cu nibli lo du'u broda kei"
status=0
"$tmp/flp0" "ganai broda gi broda" > "$tmp/profile.out" 2> "$tmp/profile.err" || status=$?
test "$status" = 1
test ! -s "$tmp/profile.out"
test "$(cat "$tmp/profile.err")" = Profile
if [[ "${2:-}" == --lean ]]; then
    toolchain=leanprover/lean4:v4.35.0
    elan toolchain list | grep -Fx "$toolchain" >/dev/null
    timeout 120s elan run "$toolchain" lean --version
    prefix='ELABORATED (not proved): '
    positive=$("$tmp/flp0" "lo du'u broda kei cu nibli lo du'u broda kei")
    negative=$("$tmp/flp0" "lo du'u broda kei cu nibli lo du'u brode kei")
    test "$positive" = "${prefix}(P0 -> P0)"
    test "$negative" = "${prefix}(P0 -> P1)"
    printf 'theorem flpIdentity (P0 : Prop) : %s := fun h => h\n#print axioms flpIdentity\n' "${positive#"$prefix"}" > "$tmp/Positive.lean"
    printf 'theorem flpInvalid (P0 P1 : Prop) : %s := fun h => h\n' "${negative#"$prefix"}" > "$tmp/Negative.lean"
    timeout 120s elan run "$toolchain" lean "$tmp/Positive.lean" | tee "$tmp/positive.log"
    grep -Fx "'flpIdentity' does not depend on any axioms" "$tmp/positive.log"
    status=0
    timeout 120s elan run "$toolchain" lean "$tmp/Negative.lean" > "$tmp/negative.log" 2>&1 || status=$?
    test "$status" = 1
    cat "$tmp/negative.log"
    grep -i 'type mismatch' "$tmp/negative.log"
fi
