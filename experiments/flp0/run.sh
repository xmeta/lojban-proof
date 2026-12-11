#!/usr/bin/env bash
set -euo pipefail
upstream=$(realpath "${1:?usage: run.sh /path/to/lojban_peg_rs}")
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
test "$(git -C "$upstream" rev-parse HEAD)" = 43f60919872aa704b4def08ad6fba74c49c4a6c0
test -z "$(git -C "$upstream" status --porcelain)"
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
if "$tmp/flp0" "ganai broda gi broda"; then
    echo "Unexpected acceptance of classical construction" >&2
    exit 1
fi
if [[ "${2:-}" == --lean ]]; then
    toolchain=leanprover/lean4:v4.35.0
    elan toolchain list | grep -Fx "$toolchain" >/dev/null
    elan run "$toolchain" lean --version
    prefix='ELABORATED (not proved): '
    positive=$("$tmp/flp0" "lo du'u broda kei cu nibli lo du'u broda kei")
    negative=$("$tmp/flp0" "lo du'u broda kei cu nibli lo du'u brode kei")
    test "$positive" = "${prefix}(P0 -> P0)"
    test "$negative" = "${prefix}(P0 -> P1)"
    printf 'theorem flpIdentity (P0 : Prop) : %s := fun h => h\n#print axioms flpIdentity\n' "${positive#"$prefix"}" > "$tmp/Positive.lean"
    printf 'theorem flpInvalid (P0 P1 : Prop) : %s := fun h => h\n' "${negative#"$prefix"}" > "$tmp/Negative.lean"
    elan run "$toolchain" lean "$tmp/Positive.lean" | tee "$tmp/positive.log"
    grep -F 'does not depend on any axioms' "$tmp/positive.log"
    if elan run "$toolchain" lean "$tmp/Negative.lean" > "$tmp/negative.log" 2>&1; then
        echo "Lean unexpectedly accepted the mismatched proof" >&2
        exit 1
    fi
    cat "$tmp/negative.log"
    grep -i 'type mismatch' "$tmp/negative.log"
fi
