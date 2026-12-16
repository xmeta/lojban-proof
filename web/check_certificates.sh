#!/usr/bin/env bash
# Recheck LPFLP001 certificates saved by a real browser (web/browser_test.py
# URL DIR) with the native FLP-0 checker, without proof search or Lean.
# The receiver supplies each intended source separately from the download.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'usage: check_certificates.sh /path/to/pinned/lojban_peg_rs DIR' >&2
    exit 2
fi
upstream=$(realpath "$1")
dir=$(realpath "$2")
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
here="$root/experiments/flp0"
test "$(git -C "$upstream" rev-parse HEAD)" = bf8760c5fbc25a64a760a59f2cd082e447a7d455
test -z "$(git -C "$upstream" status --porcelain)"
(cd "$upstream" && sha256sum --check --status -) < "$here/peg.sha256"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
# Same native build as experiments/flp0/run-e2e.sh, in a separate process.
cargo build --manifest-path "$upstream/Cargo.toml" --target-dir "$tmp/peg" --release --offline --locked --lib
cargo build --manifest-path "$root/Cargo.toml" --target-dir "$tmp/core" --release --offline --locked --lib
rustc --edition=2021 -D warnings --extern "lojban_peg_rs=$tmp/peg/release/liblojban_peg_rs.rlib" \
    --extern "lojban_proof=$tmp/core/release/liblojban_proof.rlib" "$here/src/prove_main.rs" -o "$tmp/flp0-prove"
check=$tmp/flp0-prove

accept() {
    "$check" --check-certificate "$1" < "$2" > "$tmp/out"
    test "$(cat "$tmp/out")" = 'SOURCE_CERTIFICATE_VERIFIED; RUST_VERIFIED; LEAN_NOT_RUN'
}
reject() {
    local status=0
    "$check" --check-certificate "$1" < "$2" > "$tmp/out" 2> "$tmp/err" || status=$?
    test "$status" = "$3"
    test ! -s "$tmp/out"
    grep -Fx "$4" "$tmp/err" > /dev/null
}

names=(identity composition)
for name in "${names[@]}"; do
    source=$(cat "$dir/$name.src")
    accept "$source" "$dir/$name.lpf"
    # The browser bytes are exactly the native export for the same source.
    "$check" --certificate "$source" > "$tmp/native.lpf" 2> /dev/null
    cmp "$tmp/native.lpf" "$dir/$name.lpf"
    size=$(stat -c %s "$dir/$name.lpf")
    # Truncation, a changed final proof byte and trailing data.
    head -c $((size - 1)) "$dir/$name.lpf" > "$tmp/cut.lpf"
    reject "$source" "$tmp/cut.lpf" 6 CERTIFICATE_REJECTED
    python3 -I -c 'import sys; b=bytearray(open(sys.argv[1],"rb").read()); b[-1]^=1; open(sys.argv[2],"wb").write(b)' \
        "$dir/$name.lpf" "$tmp/flip.lpf"
    reject "$source" "$tmp/flip.lpf" 6 CERTIFICATE_REJECTED
    { cat "$dir/$name.lpf"; printf x; } > "$tmp/long.lpf"
    reject "$source" "$tmp/long.lpf" 6 CERTIFICATE_REJECTED
done
# Another provable source of the same shape (P1 -> P1) is not interchangeable.
reject "lo du'u brode kei cu nibli lo du'u brode kei" "$dir/identity.lpf" 6 CERTIFICATE_REJECTED
# Swapping two valid proofs of different provable sources fails both ways.
reject "$(cat "$dir/identity.src")" "$dir/composition.lpf" 6 CERTIFICATE_REJECTED
reject "$(cat "$dir/composition.src")" "$dir/identity.lpf" 6 CERTIFICATE_REJECTED
# Even if the embedded source header is rewritten to the intended source,
# the composition witness does not prove identity.
python3 -I - "$dir/identity.src" "$dir/composition.lpf" "$tmp/forged.lpf" <<'EOF'
import struct, sys
src = open(sys.argv[1], "rb").read()
cert = open(sys.argv[2], "rb").read()
n, c = struct.unpack_from("<II", cert, 8)
core = cert[16 + n:]
assert len(core) == c
open(sys.argv[3], "wb").write(b"LPFLP001" + struct.pack("<II", len(src), c) + src + core)
EOF
reject "$(cat "$dir/identity.src")" "$tmp/forged.lpf" 6 CERTIFICATE_REJECTED
echo "browser certificates rechecked natively: ${names[*]}"
