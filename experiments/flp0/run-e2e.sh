#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 && ( $# != 3 || ( "$2" != --explain-ir && "$2" != --explain && "$2" != --verify && "$2" != --countermodel && "$2" != --certificate && "$2" != --check-certificate && "$2" != --countermodel-artifact && "$2" != --check-countermodel && "$2" != --session && "$2" != --resume ) ) ]]; then
    echo 'usage: run-e2e.sh /path/to/authorized/lojban_peg_rs [--explain-ir|--explain|--verify|--countermodel|--certificate|--check-certificate|--countermodel-artifact|--check-countermodel|--session FORMULA|--resume SAVED]' >&2
    exit 2
fi
upstream=$(realpath "$1")
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
test "$(git -C "$upstream" rev-parse HEAD)" = bf8760c5fbc25a64a760a59f2cd082e447a7d455
test -z "$(git -C "$upstream" status --porcelain)"
(cd "$upstream" && sha256sum --check --status -) < "$here/peg.sha256"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cargo build --manifest-path "$upstream/Cargo.toml" --target-dir "$tmp/peg" --release --offline --locked --lib
cargo build --manifest-path "$root/Cargo.toml" --target-dir "$tmp/core" --release --offline --locked --lib
peg="$tmp/peg/release/liblojban_peg_rs.rlib"
core="$tmp/core/release/liblojban_proof.rlib"
rustc --edition=2021 -D warnings --extern "lojban_peg_rs=$peg" --extern "lojban_proof=$core" "$here/src/prove_main.rs" -o "$tmp/flp0-prove"
if [[ $# == 3 && ( "$2" == --explain || "$2" == --explain-ir ) ]]; then
    "$tmp/flp0-prove" "$2" "$3"
    exit 0
fi
if [[ $# == 3 && "$2" == --countermodel ]]; then
    "$tmp/flp0-prove" --countermodel "$3"
    exit 0
fi
if [[ $# == 3 && ( "$2" == --certificate || "$2" == --check-certificate || "$2" == --countermodel-artifact || "$2" == --check-countermodel || "$2" == --session || "$2" == --resume ) ]]; then
    "$tmp/flp0-prove" "$2" "$3"
    exit 0
fi
toolchain=leanprover/lean4:v4.35.0
audit_lean() {
    local status=$1 log=$2
    case "$status" in
        124|137) echo LEAN_TIMEOUT >&2; return 7 ;;
        0) ;;
        *) echo "LEAN_FAILED: exit $status" >&2; cat "$log" >&2; return 8 ;;
    esac
    if ! cmp -s "$log" <(printf "%s\n" "'flpTheorem' does not depend on any axioms"); then
        echo LEAN_AUDIT_FAILED >&2
        cat "$log" >&2
        return 9
    fi
}
verify() {
    local source=$1 status=0
    "$tmp/flp0-prove" "$source" > "$tmp/Proof.lean" 2> "$tmp/proof.status" || status=$?
    cat "$tmp/proof.status" >&2
    if [[ $status != 0 ]]; then return "$status"; fi
    if [[ $(cat "$tmp/proof.status") != 'RUST_VERIFIED; LEAN_NOT_RUN' ]]; then
        echo INTERNAL_ERROR >&2
        return 5
    fi
    if ! elan toolchain list | grep -Fx "$toolchain" >/dev/null; then
        echo LEAN_UNAVAILABLE >&2
        return 8
    fi
    timeout -k 5s 120s elan run "$toolchain" lean "$tmp/Proof.lean" > "$tmp/lean.log" 2>&1 || status=$?
    audit_lean "$status" "$tmp/lean.log" || return $?
    cat "$tmp/Proof.lean"
    echo LEAN_VERIFIED >&2
}
if [[ $# == 3 ]]; then
    verify "$3"
    exit 0
fi
# Exercise the audit independently of the real Lean invocations below.
audit_negative() {
    local actual=0
    printf '%s\n' "$3" > "$tmp/audit.log"
    audit_lean "$1" "$tmp/audit.log" 2> "$tmp/audit.err" || actual=$?
    test "$actual" = "$2"
    grep -Fx "$4" "$tmp/audit.err"
}
audit_negative 124 7 "" LEAN_TIMEOUT
audit_negative 1 8 "'flpTheorem' does not depend on any axioms" "LEAN_FAILED: exit 1"
audit_negative 0 9 "'flpTheorem' depends on axioms: [sorryAx]" LEAN_AUDIT_FAILED
audit_negative 0 9 "'flpTheorem' does not depend on any axioms"$'\nwarning' LEAN_AUDIT_FAILED
# Inject a bad audit only in this subshell. No candidate may leak on stdout.
(
    timeout() { echo "'flpTheorem' depends on axioms: [sorryAx]"; }
    rejected=0
    verify "lo du'u broda kei cu nibli lo du'u broda kei" > "$tmp/blocked" 2> "$tmp/blocked.err" || rejected=$?
    test "$rejected" = 9
    test ! -s "$tmp/blocked"
    grep -Fx LEAN_AUDIT_FAILED "$tmp/blocked.err"
)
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
# P -> (Q -> P) shifts the second P under two implication binders.
"$tmp/flp0-prove" --explain-ir "lo du'u broda kei cu nibli lo du'u lo du'u brode kei cu nibli lo du'u broda kei kei" > "$tmp/ir" 2> "$tmp/status"
test "$(cat "$tmp/status")" = 'ELABORATED; PROOF_NOT_RUN'
diff -u "$here/trace-v1.tsv" "$tmp/ir"
"$tmp/flp0-prove" --countermodel "lo du'u broda kei cu nibli lo du'u brode kei" > "$tmp/model" 2> "$tmp/status"
test "$(cat "$tmp/status")" = 'ELABORATED; MODEL_SEARCH_COMPLETE; PROOF_NOT_RUN'
cmp "$tmp/model" <(printf 'REFUTED_WITH_MODEL\nP0=true\nP1=false\nP2=false\n')
"$tmp/flp0-prove" --countermodel "lo du'u broda kei cu nibli lo du'u broda kei" > "$tmp/model"
cmp "$tmp/model" <(printf 'NO_COUNTERMODEL_WITHIN_BOUND\n')
positive() {
    local name=$1 source=$2 expected=$3
    verify "$source" > "$tmp/$name.lean"
    grep -F " : $expected := " "$tmp/$name.lean"
    cat "$tmp/lean.log"
    printf 'LEAN_VERIFIED: %s\n' "$name"
}
negative() {
    local source=$1 code=$2 diagnostic=$3 status=0
    verify "$source" > "$tmp/rejected.out" 2> "$tmp/rejected.err" || status=$?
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
# Source-bound export and independent verification in fresh CLI processes.
src="lo du'u broda kei cu nibli lo du'u broda kei"
other="lo du'u brode kei cu nibli lo du'u brode kei"
"$tmp/flp0-prove" --certificate "$src" > "$tmp/source.lpf" 2> "$tmp/status"
grep -Fx 'SOURCE_CERTIFICATE_EXPORTED; RUST_VERIFIED; LEAN_NOT_RUN' "$tmp/status"
"$tmp/flp0-prove" --certificate "$src" > "$tmp/repeat.lpf" 2> "$tmp/status"
cmp "$tmp/source.lpf" "$tmp/repeat.lpf"
"$tmp/flp0-prove" --check-certificate "$src" < "$tmp/source.lpf" > "$tmp/report"
grep -Fx 'SOURCE_CERTIFICATE_VERIFIED; RUST_VERIFIED; LEAN_NOT_RUN' "$tmp/report"
"$tmp/flp0-prove" --certificate "$other" > "$tmp/other.lpf"
# Both the outer source and the inner checked theorem must match. An
# attacker who changes the source in a valid artifact is still rejected.
python3 - "$tmp/other.lpf" "$tmp/forged.lpf" "$src" <<'PY'
import pathlib, struct, sys
data = pathlib.Path(sys.argv[1]).read_bytes()
n, c = struct.unpack_from("<II", data, 8)
src = sys.argv[3].encode()
assert len(data) == 16 + n + c
pathlib.Path(sys.argv[2]).write_bytes(data[:8] + struct.pack("<II", len(src), c) + src + data[16+n:])
PY
for artifact in "$tmp/other.lpf" "$tmp/forged.lpf"; do
    status=0
    "$tmp/flp0-prove" --check-certificate "$src" < "$artifact" > "$tmp/rejected.out" 2> "$tmp/rejected.err" || status=$?
    test "$status" = 6
    test ! -s "$tmp/rejected.out"
    grep -Fx CERTIFICATE_REJECTED "$tmp/rejected.err"
done
# Check the exact certificate witness in the reference Lean environment.
python3 - "$tmp/source.lpf" "$tmp/core.lpc" <<'PY'
import pathlib, struct, sys
data = pathlib.Path(sys.argv[1]).read_bytes()
n, c = struct.unpack_from("<II", data, 8)
assert len(data) == 16 + n + c
pathlib.Path(sys.argv[2]).write_bytes(data[16+n:])
PY
cargo run --manifest-path "$root/Cargo.toml" --target-dir "$tmp/core" --release --locked --offline --quiet --example proof_certificate -- lean < "$tmp/core.lpc" > "$tmp/SourceCertificate.lean"
# A separate reference goal catches a plausible but wrong translation.
printf '\ntheorem expected (P Q R : Prop) : P -> P := lp0 P Q R\n#print axioms expected\n' >> "$tmp/SourceCertificate.lean"
timeout -k 5s 120s elan run "$toolchain" lean "$tmp/SourceCertificate.lean" > "$tmp/source-lean.log" 2>&1
printf "'lp0' does not depend on any axioms\n'expected' does not depend on any axioms\n" > "$tmp/source-lean.expected"
diff -u "$tmp/source-lean.expected" "$tmp/source-lean.log"
echo FLP0_SOURCE_CERTIFICATE_PASSED
model_src="lo du'u broda kei cu nibli lo du'u brode kei"
"$tmp/flp0-prove" --countermodel-artifact "$model_src" > "$tmp/model.lpb"
"$tmp/flp0-prove" --countermodel-artifact "$model_src" > "$tmp/model-repeat.lpb"
cmp "$tmp/model.lpb" "$tmp/model-repeat.lpb"
"$tmp/flp0-prove" --check-countermodel "$model_src" < "$tmp/model.lpb" > "$tmp/model-status"
grep -Fx 'REFUTED_WITH_MODEL; ARTIFACT_VERIFIED; PROOF_NOT_RUN' "$tmp/model-status"
status=0
"$tmp/flp0-prove" --check-countermodel "brode" < "$tmp/model.lpb" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 6
test ! -s "$tmp/rejected"
grep -Fx MODEL_REJECTED "$tmp/rejected.err"
status=0
"$tmp/flp0-prove" --countermodel-artifact "$src" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 3
test ! -s "$tmp/rejected"
grep -Fx NO_COUNTERMODEL_WITHIN_BOUND "$tmp/rejected.err"
echo FLP0_MODEL_ARTIFACT_PASSED
# Interactive session (#50): goals shown in Lojban with original ranges.
session_src="lo du'u lo du'u brode kei cu nibli lo du'u brodi kei kei cu nibli lo du'u lo du'u lo du'u broda kei cu nibli lo du'u brode kei kei cu nibli lo du'u lo du'u broda kei cu nibli lo du'u brodi kei kei kei"
printf 'intro h0\nintro h1\nintro h2\napply h0\napply h2\napply h1\nexact h1\nundo\napply h1\nexact h2\nshow\n' |
    "$tmp/flp0-prove" --session "$session_src" > "$tmp/session.out" 2> "$tmp/session.err"
grep -Fx 'PROVED; RUST_VERIFIED; LEAN_NOT_RUN' "$tmp/session.err"
diff -u "$here/session-v1.txt" "$tmp/session.out"
status=0
printf 'intro h0\n' | "$tmp/flp0-prove" --session "$session_src" > "$tmp/session.out" 2> "$tmp/session.err" || status=$?
test "$status" = 3
grep -Fx 'OPEN; NOT_PROVED' "$tmp/session.err"
if grep -F PROVED "$tmp/session.out"; then exit 1; fi
status=0
printf 'intro h0\n' | "$tmp/flp0-prove" --session "ganai broda gi broda" > "$tmp/session.out" 2> /dev/null || status=$?
test "$status" = 1
test ! -s "$tmp/session.out"
# Command budget: 256 lines (blank ones count) are fine, a 257th is LIMIT
# with exit 4 even though the proof was already complete.
id_src="lo du'u broda kei cu nibli lo du'u broda kei"
status=0
{ printf 'intro h0\nexact h0\n'; printf '%.0s\n' $(seq 254); } > "$tmp/session.in"
test "$(wc -l < "$tmp/session.in")" -eq 256
"$tmp/flp0-prove" --session "$id_src" < "$tmp/session.in" > "$tmp/session.out" 2> "$tmp/session.err" || status=$?
test "$status" = 0
if grep -F LIMIT "$tmp/session.out"; then exit 1; fi
printf 'foo\n' >> "$tmp/session.in"
status=0
"$tmp/flp0-prove" --session "$id_src" < "$tmp/session.in" > "$tmp/session.out" 2> "$tmp/session.err" || status=$?
test "$status" = 4
grep -Fx LIMIT "$tmp/session.err"
test "$(tail -n 1 "$tmp/session.out")" = "$(printf 'LIMIT\tcommand limit')"
if grep -F RUST_VERIFIED "$tmp/session.err"; then exit 1; fi
# A real client keeps stdin open and waits for each response.
python3 - "$tmp/flp0-prove" "$id_src" <<'PY'
import signal, subprocess, sys
# A batch-only reader would block forever waiting for EOF; fail instead.
signal.alarm(30)
p = subprocess.Popen([sys.argv[1], "--session", sys.argv[2]], stdin=subprocess.PIPE,
                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
def response():
    lines = []
    while True:
        line = p.stdout.readline()
        assert line, lines
        if line == "READY\n":
            return lines
        lines.append(line.rstrip("\n"))
def send(command):
    p.stdin.write(command + "\n")
    p.stdin.flush()
    return response()
first = response()
assert first[0] == "ELABORATED" and first[-1].startswith("goal\t1\tP0 -> P0\t"), first
assert send("exact h0")[:2] == ["> exact h0", "REJECTED\tunknown hypothesis h0"]
r = send("exact missing\tna\x1bme")
assert r[:2] == ["> exact missing\\u{9}na\\u{1b}me", "REJECTED\tunknown hypothesis missing\\u{9}na\\u{1b}me"], r
assert r[2:] == first[1:], r
r = send("intro h0")
assert r[1] == "ACCEPTED" and r[-1] == "goal\t1\tP0\tbroda\t35..40\tbroda", r
assert send("exact h0") == ["> exact h0", "PROVED\tRUST_VERIFIED; LEAN_NOT_RUN"]
assert send("undo")[1] == "UNDONE"
assert send("redo") == ["> redo", "REDONE", "PROVED\tRUST_VERIFIED; LEAN_NOT_RUN"]
assert send("undo")[1] == "UNDONE"
assert send("exact h0")[1] == "PROVED\tRUST_VERIFIED; LEAN_NOT_RUN"
assert send("redo") == ["> redo", "REJECTED\tnothing to redo"]
assert send("show") == ["> show", "REPLAY", "intro h0", "exact h0"]
out, err = p.communicate()
assert out == "" and err == "PROVED; RUST_VERIFIED; LEAN_NOT_RUN\n", (out, err)
assert p.returncode == 0
PY
# Save and resume: the record holds only source and accepted tactics; on
# resume the source is parsed again and every step replays.
printf 'intro h0\nsave\n' | "$tmp/flp0-prove" --session "$id_src" > "$tmp/save.out" 2> /dev/null || test "$?" = 3
sed -n '/^SAVED$/,/^end$/p' "$tmp/save.out" | sed '1d' > "$tmp/open.lps"
test "$(cat "$tmp/open.lps")" = "$(printf 'LPSESSION\tv1\nsource\t%s\nstep\tintro h0\nend' "$id_src")"
printf 'exact h0\n' | "$tmp/flp0-prove" --resume "$tmp/open.lps" > "$tmp/resume.out" 2> "$tmp/resume.err"
grep -Fx 'PROVED; RUST_VERIFIED; LEAN_NOT_RUN' "$tmp/resume.err"
grep -Fx '> intro h0' "$tmp/resume.out"
test "$(grep -c '^PROVED' "$tmp/resume.out")" = 1
# A saved complete proof is rechecked with no further input.
{ head -n 3 "$tmp/open.lps"; printf 'step\texact h0\nend\n'; } > "$tmp/done.lps"
"$tmp/flp0-prove" --resume "$tmp/done.lps" < /dev/null > "$tmp/resume.out" 2> "$tmp/resume.err"
grep -Fx 'PROVED; RUST_VERIFIED; LEAN_NOT_RUN' "$tmp/resume.err"
# Edited steps, a different source and malformed records show nothing.
for edit in 's/step\tintro h0/step\texact h0/' 's/broda kei$/brode kei/' 's/^end$/fin/'; do
    sed "$edit" "$tmp/done.lps" > "$tmp/bad.lps"
    status=0
    "$tmp/flp0-prove" --resume "$tmp/bad.lps" < /dev/null > "$tmp/resume.out" 2> "$tmp/resume.err" || status=$?
    test "$status" = 1
    test ! -s "$tmp/resume.out"
    grep -F SESSION_REJECTED "$tmp/resume.err"
done
status=0
"$tmp/flp0-prove" --resume "$tmp/missing.lps" < /dev/null > "$tmp/resume.out" 2> "$tmp/resume.err" || status=$?
test "$status" = 5
test ! -s "$tmp/resume.out"
grep -Fx SESSION_UNREADABLE "$tmp/resume.err"
echo FLP0_SESSION_PASSED
