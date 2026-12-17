#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 && $# != 5 ]]; then
  echo 'usage: run.sh PEG [explain-ir|explain|verify|bound-certificate|check-bound-certificate|countermodel|countermodel-artifact|check-countermodel|countermodel-assuming|countermodel-assuming-artifact|check-countermodel-assuming ENV INDEX SOURCE]' >&2; exit 2
fi
peg=$(realpath "$1")
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../.." && pwd)
test "$(git -C "$peg" rev-parse HEAD)" = bf8760c5fbc25a64a760a59f2cd082e447a7d455
test -z "$(git -C "$peg" status --porcelain)"
(cd "$peg" && sha256sum --check --status -) < "$here/../flp0/peg.sha256"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cargo build --manifest-path "$peg/Cargo.toml" --target-dir "$tmp/peg" --release --offline --locked --lib
cargo build --manifest-path "$root/Cargo.toml" --target-dir "$tmp/core" --release --offline --locked --lib
common=(--edition=2021 -D warnings --extern "lojban_peg_rs=$tmp/peg/release/liblojban_peg_rs.rlib" --extern "lojban_proof=$tmp/core/release/liblojban_proof.rlib" "$here/src/main.rs")
rustc "${common[@]}" -o "$tmp/flp1"
toolchain=leanprover/lean4:v4.35.0
audit() {
  local status=$1 log=$2
  case "$status" in
    124|137) echo LEAN_TIMEOUT >&2; return 7;;
    0) ;;
    *) cat "$log" >&2; return 8;;
  esac
  cmp -s "$log" <(printf '%s\n' "'flpTheorem' does not depend on any axioms") || { echo LEAN_AUDIT_FAILED >&2; return 9; }
}
flp_failure() {
  case "$1" in
    3) return 3;;
    124|137) echo FLP_TIMEOUT >&2; return 4;;
    *) echo "FLP_PROCESS_FAILED ($1)" >&2; return 5;;
  esac
}
verify() {
  local env=$1 index=$2 source=$3 status=0 verdict
  # Bound even a path replacement race during open; the verifier uses a
  # single bounded read and elaboration for both backends.
  timeout -k 2s 15s "$tmp/flp1" verify "$env" "$index" "$source" > "$tmp/Proof.lean" 2> "$tmp/status" || status=$?
  if (( status != 0 )); then
    cat "$tmp/status" >&2
    flp_failure "$status" || return $?
  fi
  case "$(cat "$tmp/status")" in
    'ELABORATED; LEAN_NOT_RUN; RUST=Verified') verdict=RUST_VERIFIED;;
    'ELABORATED; LEAN_NOT_RUN; RUST=Unsupported'|'ELABORATED; LEAN_NOT_RUN; RUST=UnsupportedEquality') verdict=RUST_UNSUPPORTED;;
    'ELABORATED; LEAN_NOT_RUN; RUST=NotFound') verdict=RUST_NOT_FOUND;;
    'ELABORATED; LEAN_NOT_RUN; RUST=Limit') verdict=RUST_LIMIT;;
    *) echo RUST_CHECK_FAILED >&2; return 5;;
  esac
  elan toolchain list | grep -Fx "$toolchain" >/dev/null || return 8
  timeout -k 5s 120s elan run "$toolchain" lean "$tmp/Proof.lean" > "$tmp/lean.log" 2>&1 || status=$?
  audit "$status" "$tmp/lean.log" || return $?
  echo "$verdict" >&2
  cat "$tmp/Proof.lean"
  echo LEAN_VERIFIED >&2
}
if [[ $# == 5 ]]; then
  case "$2" in
    explain) "$tmp/flp1" explain "$3" "$4" "$5";;
    verify) verify "$3" "$4" "$5";;
    explain-ir|bound-certificate|check-bound-certificate|countermodel|countermodel-artifact|check-countermodel|countermodel-assuming|countermodel-assuming-artifact|check-countermodel-assuming) timeout -k 2s 15s "$tmp/flp1" "$2" "$3" "$4" "$5";;
    *) exit 2;;
  esac
  exit 0
fi
rustc --test "${common[@]}" -o "$tmp/tests"
"$tmp/tests"
printf "ko'a\t-\tA\nko'e\t-\tA\nko'i\t-\tB\nblanu\t-\tA\nxunre\t-\tA\nprami\t-\tA,B\nbu'a\t-\tA\nbu'e\t-\tA,B\nbu'i\t-\tA\nda\t-\tA\ndi\t-\tB\n" > "$tmp/env"
positive() {
  local name=$1 idx=$2 source=$3 expected=$4 rust=$5
  verify "$tmp/env" "$idx" "$source" > "$tmp/proof" 2> "$tmp/verdict"
  grep -F " : $expected := by" "$tmp/proof"
  grep -Fx "$rust" "$tmp/verdict"
  grep -Fx LEAN_VERIFIED "$tmp/verdict"
  echo "PASS $name"
}
positive unary 0 "ro bu'a ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'a kei" "(∀ (b0 : A -> Prop), (∀ (b1 : A), ((b0 b1) -> (b0 b1))))" RUST_VERIFIED
positive binary 0 "ro bu'e ro da ro di zo'u lo du'u da cu bu'e di kei cu nibli lo du'u da cu bu'e di kei" "(∀ (b0 : A -> B -> Prop), (∀ (b1 : A), (∀ (b2 : B), ((b0 b1 b2) -> (b0 b1 b2)))))" RUST_VERIFIED
positive existential 0 "su'o bu'a ro da zo'u da cu bu'a" "(Exists (fun (b0 : A -> Prop) => (∀ (b1 : A), (b0 b1))))" RUST_UNSUPPORTED
positive discourse 1 "ko'a cu blanu .i lo du'u go'i kei cu nibli lo du'u go'i kei" "((p3 p0) -> (p3 p0))" RUST_VERIFIED
positive alias 1 "ko'a cu blanu cei broda xi pa .i lo du'u broda xipa kei cu nibli lo du'u broda xi pa kei" "((p3 p0) -> (p3 p0))" RUST_VERIFIED
positive shadow 0 "ro da zo'u lo du'u ro da zo'u da cu blanu kei cu nibli lo du'u ro da zo'u da cu blanu kei" "(∀ (b0 : A), ((∀ (b1 : A), (p3 b1)) -> (∀ (b2 : A), (p3 b2))))" RUST_VERIFIED
positive existential_elimination 0 "ro bu'a ro bu'i zo'u lo du'u su'o da zo'u da cu bu'a kei cu nibli lo du'u lo du'u ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'i kei kei cu nibli lo du'u su'o da zo'u da cu bu'i kei kei" "(∀ (b0 : A -> Prop), (∀ (b1 : A -> Prop), ((Exists (fun (b2 : A) => (b0 b2))) -> ((∀ (b3 : A), ((b0 b3) -> (b1 b3))) -> (Exists (fun (b4 : A) => (b1 b4)))))))" RUST_UNSUPPORTED
# Homogeneous equality uses the actual Lean Eq, not an arbitrary predicate.
positive equality_reflexive 0 "ro da zo'u da cu du da" "(∀ (b0 : A), (b0 = b0))" RUST_VERIFIED
positive equality_symmetry 0 "lo du'u ko'a cu du ko'e kei cu nibli lo du'u ko'e cu du ko'a kei" "((p0 = p1) -> (p1 = p0))" RUST_VERIFIED
positive equality_transitive 0 "ro da zo'u lo du'u ko'a cu du ko'e kei cu nibli lo du'u lo du'u ko'e cu du da kei cu nibli lo du'u ko'a cu du da kei kei" "(∀ (b0 : A), ((p0 = p1) -> ((p1 = b0) -> (p0 = b0))))" RUST_VERIFIED
# The selected equality may be referenced, but not used as an assumption.
positive equality_reverse_chain 0 "ro da zo'u lo du'u ko'e cu du ko'a kei cu nibli lo du'u lo du'u da cu du ko'e kei cu nibli lo du'u ko'a cu du da kei kei" "(∀ (b0 : A), ((p1 = p0) -> ((b0 = p1) -> (p0 = b0))))" RUST_VERIFIED
positive equality_reference 1 "ko'a cu du ko'a .i go'i" "(p0 = p0)" RUST_VERIFIED
# Predicate substitution preserves argument positions and resolved predicate identity.
eq_unary="lo du'u ko'a cu du ko'e kei cu nibli lo du'u lo du'u ko'a cu blanu kei cu nibli lo du'u ko'e cu blanu kei kei"
eq_binary="ro di zo'u lo du'u ko'a cu du ko'e kei cu nibli lo du'u lo du'u ko'i cu du di kei cu nibli lo du'u lo du'u ko'a cu prami ko'i kei cu nibli lo du'u ko'e cu prami di kei kei kei"
positive equality_predicate_unary 0 "$eq_unary" "((p0 = p1) -> ((p3 p0) -> (p3 p1)))" RUST_VERIFIED
positive equality_predicate_binary 0 "$eq_binary" "(∀ (b0 : B), ((p0 = p1) -> ((p2 = b0) -> ((p4 p0 p2) -> (p4 p1 b0)))))" RUST_VERIFIED
status=0
verify "$tmp/env" 0 "ko'a cu du ko'e" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 8
test ! -s "$tmp/rejected"
for source in "ko'a cu du ko'i" "ko'a cu du cei broda ko'e" "ko'a cu du" "ko'a du ko'e"; do
  status=0
  verify "$tmp/env" 0 "$source" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
  test "$status" = 3
  test ! -s "$tmp/rejected"
done
"$tmp/flp1" explain-ir "$tmp/env" 0 "ko'a cu du ko'a" > "$tmp/eq-trace" 2> "$tmp/eq-status"
grep -F 'FLP-1/v2' "$tmp/eq-trace"
grep -F $'\tEq\t' "$tmp/eq-trace"
grep -Fx 'RUST_GOAL_CHECKED; PROOF_NOT_RUN; LEAN_NOT_RUN' "$tmp/eq-status"
# New equality envelopes are rechecked in a separate process.
eq_source="lo du'u ko'a cu du ko'e kei cu nibli lo du'u ko'e cu du ko'a kei"
"$tmp/flp1" bound-certificate "$tmp/env" 0 "$eq_source" > "$tmp/eq.lpf"
"$tmp/flp1" bound-certificate "$tmp/env" 0 "$eq_source" > "$tmp/eq2.lpf"
cmp "$tmp/eq.lpf" "$tmp/eq2.lpf"
test "$(head -c 8 "$tmp/eq.lpf")" = LPFLP102
"$tmp/flp1" check-bound-certificate "$tmp/env" 0 "$eq_source" < "$tmp/eq.lpf" > "$tmp/eq-check"
grep -Fx 'BOUND_CERTIFICATE_VERIFIED; RUST_VERIFIED; LEAN_NOT_RUN' "$tmp/eq-check"
status=0
"$tmp/flp1" bound-certificate "$tmp/env" 0 "ko'a cu du ko'e" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 5
grep -Fx 'bound certificate: NotFound' "$tmp/rejected.err"
test ! -s "$tmp/rejected"
# Extract the exact checked envelope's core, never regenerate a proof.
extract_eq_core() {
python3 - "$1" "$2" <<'PYEOF'
import struct, sys
from pathlib import Path
data = Path(sys.argv[1]).read_bytes()
assert data[:8] == b"LPFLP102"
e, s, c, i = struct.unpack_from("<IIII", data, 8)
assert i == 0 and len(data) == 24 + e + s + c
Path(sys.argv[2]).write_bytes(data[24+e+s:])
PYEOF
}
extract_eq_core "$tmp/eq.lpf" "$tmp/eq-core.lpc"
cargo run --manifest-path "$root/Cargo.toml" --target-dir "$tmp/core" --release --locked --offline --quiet --example proof_certificate -- lean-v2 < "$tmp/eq-core.lpc" > "$tmp/EqReplay.lean"
# Independent expected type with the exact environment parameter order.
cat >> "$tmp/EqReplay.lean" <<'EOF'
example (A B : Type) (a b : A) (c : B) (P : A → Prop) (R : A → B → Prop) (Q : A → Prop) :
    a = b → b = a := lp0 A B a b c P R Q
EOF
timeout -k 5s 120s elan run "$toolchain" lean "$tmp/EqReplay.lean" > "$tmp/eq-replay.log" 2>&1 || { cat "$tmp/eq-replay.log"; exit 1; }
cmp "$tmp/eq-replay.log" <(printf "%s\n" "'lp0' does not depend on any axioms")
# Replay a persisted binary predicate substitution, including the nested
# transports and two different typed argument domains.
"$tmp/flp1" bound-certificate "$tmp/env" 0 "$eq_binary" > "$tmp/eq-predicate.lpf"
"$tmp/flp1" check-bound-certificate "$tmp/env" 0 "$eq_binary" < "$tmp/eq-predicate.lpf" > "$tmp/eq-predicate-check"
grep -Fx 'BOUND_CERTIFICATE_VERIFIED; RUST_VERIFIED; LEAN_NOT_RUN' "$tmp/eq-predicate-check"
extract_eq_core "$tmp/eq-predicate.lpf" "$tmp/eq-predicate-core.lpc"
cargo run --manifest-path "$root/Cargo.toml" --target-dir "$tmp/core" --release --locked --offline --quiet --example proof_certificate -- lean-v2 < "$tmp/eq-predicate-core.lpc" > "$tmp/EqPredicateReplay.lean"
cat >> "$tmp/EqPredicateReplay.lean" <<'EOF'
example (A B : Type) (a b : A) (c : B) (P : A → Prop) (R : A → B → Prop) (Q : A → Prop) :
    ∀ d : B, a = b → c = d → R a c → R b d := lp0 A B a b c P R Q
EOF
timeout -k 5s 120s elan run "$toolchain" lean "$tmp/EqPredicateReplay.lean" > "$tmp/eq-predicate-replay.log" 2>&1 || { cat "$tmp/eq-predicate-replay.log"; exit 1; }
cmp "$tmp/eq-predicate-replay.log" <(printf "%s\n" "'lp0' does not depend on any axioms")
echo FLP1_PREDICATE_WITNESS_REPLAY_PASSED
echo FLP1_EQUALITY_WITNESS_REPLAY_PASSED
echo FLP1_EQUALITY_CERTIFICATE_PASSED

status=0
verify "$tmp/env" 0 "ro bu'a ro da zo'u da cu bu'a" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 8
test ! -s "$tmp/rejected"
cat "$tmp/rejected.err"
grep -Ei 'unsolved goals|tactic.*failed|type mismatch|assumption' "$tmp/rejected.err"
status=0
verify "$tmp/env" 0 "su'o da zo'u da cu blanu" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 8
test ! -s "$tmp/rejected"
grep -Ei 'unsolved goals|tactic.*failed|type mismatch|assumption' "$tmp/rejected.err"
status=0
verify "$tmp/env" 1 "ko'a cu blanu .i go'a" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 3
test ! -s "$tmp/rejected"
grep -F UnsupportedReference "$tmp/rejected.err"
# CEI definitions with unsupported meanings or incompatible inherited places
# must fail at elaboration, not emit a candidate or start Lean.
for source in "ko'a cu na prami cei broda ko'i" "ko'a pu prami cei broda ko'i" \
  "ko'a cu prami cei broda" "ko'a cu prami cei broda ko'i .i broda ra'o" \
  "ko'a cu prami cei broda ko'i .i broda ko'e"; do
  status=0
  verify "$tmp/env" 0 "$source" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
  test "$status" = 3
  test ! -s "$tmp/rejected"
done
# A missing environment is an operational failure, not a rejected proof input.
status=0
verify "$tmp/missing-env" 0 "ro bu'a ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'a kei" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 5
test ! -s "$tmp/rejected"
grep -F 'environment metadata' "$tmp/rejected.err"
# Malformed environment contents remain an input rejection.
printf 'not-a-tsv-row\n' > "$tmp/env-malformed"
status=0
verify "$tmp/env-malformed" 0 "ro bu'a ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'a kei" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 3
test ! -s "$tmp/rejected"
grep -F 'expected base, index and type TSV fields' "$tmp/rejected.err"
# Regression for two inconsistent environment reads: reject a FIFO rather
# than consuming separate A- and B-domain snapshots. No writer is needed.
mkfifo "$tmp/env-fifo"
status=0
verify "$tmp/env-fifo" 0 "ro bu'a ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'a kei" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 3
test ! -s "$tmp/rejected"
grep -F 'environment must be a regular file' "$tmp/rejected.err"
# A changed regular environment is a distinct invocation. Both results
# must refer to the same selected document for each invocation.
printf "bu'a\t-\tA\nda\t-\tA\n" > "$tmp/env-revision"
source="ro bu'a ro da zo'u lo du'u da cu bu'a kei cu nibli lo du'u da cu bu'a kei"
verify "$tmp/env-revision" 0 "$source" > "$tmp/revision-a" 2> "$tmp/verdict"
grep -F '(b0 : A -> Prop)' "$tmp/revision-a"
grep -Fx RUST_VERIFIED "$tmp/verdict"
grep -Fx LEAN_VERIFIED "$tmp/verdict"
printf "bu'a\t-\tB\nda\t-\tB\n" > "$tmp/env-revision"
verify "$tmp/env-revision" 0 "$source" > "$tmp/revision-b" 2> "$tmp/verdict"
grep -F '(b0 : B -> Prop)' "$tmp/revision-b"
grep -Fx RUST_VERIFIED "$tmp/verdict"
grep -Fx LEAN_VERIFIED "$tmp/verdict"
if cmp -s "$tmp/revision-a" "$tmp/revision-b"; then exit 1; fi
# Recheck a source-and-environment-bound certificate in a fresh process.
printf "ko'a\t-\tA\nblanu\t-\tA\n" > "$tmp/bound-env"
bound_source="lo du'u ko'a cu blanu kei cu nibli lo du'u ko'a cu blanu kei"
"$tmp/flp1" explain-ir "$tmp/bound-env" 0 "$bound_source" > "$tmp/goal" 2> "$tmp/goal-status"
grep -Fx 'RUST_GOAL_CHECKED; PROOF_NOT_RUN; LEAN_NOT_RUN' "$tmp/goal-status"
diff -u "$here/goal-v1.tsv" "$tmp/goal"
"$tmp/flp1" bound-certificate "$tmp/bound-env" 0 "$bound_source" > "$tmp/bound.lpf"
"$tmp/flp1" check-bound-certificate "$tmp/bound-env" 0 "$bound_source" < "$tmp/bound.lpf" > "$tmp/bound-status"
grep -Fx 'BOUND_CERTIFICATE_VERIFIED; RUST_VERIFIED; LEAN_NOT_RUN' "$tmp/bound-status"
printf "ko'a\t-\tB\nblanu\t-\tB\n" > "$tmp/bound-other-env"
status=0
"$tmp/flp1" check-bound-certificate "$tmp/bound-other-env" 0 "$bound_source" < "$tmp/bound.lpf" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 3
test ! -s "$tmp/rejected"
python3 - "$tmp/bound.lpf" "$tmp/bound-core.lpc" <<'PY'
import pathlib, struct, sys
data = pathlib.Path(sys.argv[1]).read_bytes()
e, s, c, i = struct.unpack_from("<IIII", data, 8)
assert data[:8] == b"LPFLP101" and i == 0 and len(data) == 24 + e + s + c
pathlib.Path(sys.argv[2]).write_bytes(data[24+e+s:])
PY
cargo run --manifest-path "$root/Cargo.toml" --target-dir "$tmp/core" --release --locked --offline --quiet --example proof_certificate -- lean < "$tmp/bound-core.lpc" > "$tmp/Bound.lean"
printf '\ntheorem expected (A : Type) (x : A) (p : A → Prop) : p x → p x := lp0 A x p\n#print axioms expected\n' >> "$tmp/Bound.lean"
timeout -k 5s 120s elan run "$toolchain" lean "$tmp/Bound.lean" > "$tmp/bound-lean.log" 2>&1
printf "'lp0' does not depend on any axioms\n'expected' does not depend on any axioms\n" > "$tmp/bound-lean.expected"
diff -u "$tmp/bound-lean.expected" "$tmp/bound-lean.log"
echo FLP1_BOUND_CERTIFICATE_PASSED
# Finite first-order countermodels (#47): bounded search, LPFOM001 export,
# and a fresh-process recheck against the independently lowered goal.
model_source="lo du'u ko'a cu prami ko'i kei cu nibli lo du'u ko'e cu prami ko'i kei"
cat > "$tmp/model.expected" <<'MODEL'
A	2
B	1
ko'a	0
ko'e	1
ko'i	0
blanu	{}
prami	{(0,0)}
xunre	{}
MODEL
timeout -k 2s 15s "$tmp/flp1" countermodel "$tmp/env" 0 "$model_source" > "$tmp/model.txt" 2> "$tmp/model.err"
diff -u <(printf 'REFUTED_WITH_MODEL\n'; cat "$tmp/model.expected") "$tmp/model.txt"
grep -Fx 'RUST_MODEL_CHECKED; PROOF_NOT_RUN; LEAN_NOT_RUN' "$tmp/model.err"
timeout -k 2s 15s "$tmp/flp1" countermodel-artifact "$tmp/env" 0 "$model_source" > "$tmp/model.lpm"
timeout -k 2s 15s "$tmp/flp1" countermodel-artifact "$tmp/env" 0 "$model_source" | cmp - "$tmp/model.lpm"
timeout -k 2s 15s "$tmp/flp1" check-countermodel "$tmp/env" 0 "$model_source" < "$tmp/model.lpm" > "$tmp/model-check.txt"
diff -u <(printf 'COUNTERMODEL_VERIFIED; RUST_MODEL_CHECKED; LEAN_NOT_RUN\n'; cat "$tmp/model.expected") "$tmp/model-check.txt"
model_reject() {
  local expected=$1 label=$2 env=$3 source=$4 artifact=$5 status=0
  "$tmp/flp1" check-countermodel "$env" 0 "$source" < "$artifact" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
  test "$status" = "$expected"
  test ! -s "$tmp/rejected"
  grep -Fx "$label" "$tmp/rejected.err"
}
# Another goal, another environment, truncation, trailing data and a changed
# element (ko'e = ko'a makes the implication true) are all rejected.
model_reject 3 COUNTERMODEL_REJECTED "$tmp/env" "lo du'u ko'a cu prami ko'i kei cu nibli lo du'u ko'a cu prami ko'i kei" "$tmp/model.lpm"
printf "ko'a\t-\tA\nko'e\t-\tA\nko'i\t-\tA\nprami\t-\tA,A\n" > "$tmp/model-other-env"
model_reject 3 COUNTERMODEL_REJECTED "$tmp/model-other-env" "$model_source" "$tmp/model.lpm"
head -c -1 "$tmp/model.lpm" > "$tmp/model-cut.lpm"
model_reject 3 COUNTERMODEL_REJECTED "$tmp/env" "$model_source" "$tmp/model-cut.lpm"
{ cat "$tmp/model.lpm"; printf x; } > "$tmp/model-long.lpm"
model_reject 3 COUNTERMODEL_REJECTED "$tmp/env" "$model_source" "$tmp/model-long.lpm"
python3 - "$tmp/model.lpm" "$tmp/model-same.lpm" <<'PY'
import pathlib, struct, sys
data = bytearray(pathlib.Path(sys.argv[1]).read_bytes())
assert data[:8] == b"LPFLP1M1"
e, s, c, i = struct.unpack_from("<IIII", data, 8)
core = 24 + e + s
assert i == 0 and len(data) == core + c and data[core:core + 8] == b"LPFOM001"
nodes, _ = struct.unpack_from("<II", data, core + 8)
values = core + 16 + 9 * nodes + 4
assert len(data) == values + 9 * 8
# Parameters: A, B, ko'a, ko'e, ...; set ko'e (index 3) to element 0.
assert data[values + 27] == 1 and data[values + 28] == 1
data[values + 28] = 0
pathlib.Path(sys.argv[2]).write_bytes(data)
PY
model_reject 3 COUNTERMODEL_REJECTED "$tmp/env" "$model_source" "$tmp/model-same.lpm"
# The envelope binds exact names, declaration order, statement and revision:
# each of these lowers to the same IR and the same model would refute it.
printf "ko'a\t-\tA\nko'e\t-\tA\nblanu\t-\tA\n" > "$tmp/name-env"
name_source="lo du'u ko'a cu blanu kei cu nibli lo du'u ko'e cu blanu kei"
"$tmp/flp1" countermodel-artifact "$tmp/name-env" 0 "$name_source" > "$tmp/name.lpm"
"$tmp/flp1" check-countermodel "$tmp/name-env" 0 "$name_source" < "$tmp/name.lpm" > /dev/null
printf "ko'a\t-\tA\nko'i\t-\tA\nblanu\t-\tA\n" > "$tmp/renamed-env"
model_reject 3 COUNTERMODEL_REJECTED "$tmp/renamed-env" "lo du'u ko'a cu blanu kei cu nibli lo du'u ko'i cu blanu kei" "$tmp/name.lpm"
printf "ko'e\t-\tA\nblanu\t-\tA\nko'a\t-\tA\n" > "$tmp/reordered-env"
model_reject 3 COUNTERMODEL_REJECTED "$tmp/reordered-env" "$name_source" "$tmp/name.lpm"
model_reject 3 COUNTERMODEL_REJECTED "$tmp/name-env" "$name_source .i $name_source" "$tmp/name.lpm"
status=0
"$tmp/flp1" check-countermodel "$tmp/name-env" 1 "$name_source .i $name_source" < "$tmp/name.lpm" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 3
test ! -s "$tmp/rejected"
grep -Fx COUNTERMODEL_REJECTED "$tmp/rejected.err"
# Same document, index only: an artifact for statement 0 of a two-statement
# document does not check as statement 1, although both lower identically.
two="$name_source .i $name_source"
"$tmp/flp1" countermodel-artifact "$tmp/name-env" 0 "$two" > "$tmp/two.lpm"
"$tmp/flp1" check-countermodel "$tmp/name-env" 0 "$two" < "$tmp/two.lpm" > /dev/null
status=0
"$tmp/flp1" check-countermodel "$tmp/name-env" 1 "$two" < "$tmp/two.lpm" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 3
test ! -s "$tmp/rejected"
grep -Fx COUNTERMODEL_REJECTED "$tmp/rejected.err"
# No model within the bound is not a proof and exports nothing.
identity="lo du'u ko'a cu prami ko'i kei cu nibli lo du'u ko'a cu prami ko'i kei"
"$tmp/flp1" countermodel "$tmp/env" 0 "$identity" > "$tmp/model.txt"
grep -Fx NO_COUNTERMODEL_WITHIN_BOUND "$tmp/model.txt"
status=0
"$tmp/flp1" countermodel-artifact "$tmp/env" 0 "$identity" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 6
test ! -s "$tmp/rejected"
grep -Fx NO_COUNTERMODEL_WITHIN_BOUND "$tmp/rejected.err"
# Existentials have no shared-IR lowering yet.
status=0
"$tmp/flp1" countermodel "$tmp/env" 0 "su'o da zo'u da cu blanu" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
test "$status" = 3
grep -Fx UNSUPPORTED "$tmp/rejected.err"
echo FLP1_COUNTERMODEL_PASSED
# Explicit hypotheses: earlier statements are assumed only in -assuming modes.
hyp_source="ko'a cu blanu .i ko'e cu blanu"
"$tmp/flp1" countermodel "$tmp/env" 1 "$hyp_source" > "$tmp/plain.txt"
grep -Fx $'blanu\t{}' "$tmp/plain.txt"
"$tmp/flp1" countermodel-assuming "$tmp/env" 1 "$hyp_source" > "$tmp/hyp.txt"
diff -u <(printf "REFUTED_WITH_MODEL\nASSUMING\t0..1\nA\t2\nB\t1\nko'a\t0\nko'e\t1\nko'i\t0\nblanu\t{0}\nprami\t{}\nxunre\t{}\n") "$tmp/hyp.txt"
"$tmp/flp1" countermodel-assuming-artifact "$tmp/env" 1 "$hyp_source" > "$tmp/hyp.lpm"
"$tmp/flp1" check-countermodel-assuming "$tmp/env" 1 "$hyp_source" < "$tmp/hyp.lpm" > "$tmp/hyp-check.txt"
head -n 2 "$tmp/hyp-check.txt" | diff -u <(printf 'COUNTERMODEL_VERIFIED; RUST_MODEL_CHECKED; LEAN_NOT_RUN\nASSUMING\t0..1\n') -
"$tmp/flp1" countermodel-artifact "$tmp/env" 1 "$hyp_source" > "$tmp/plain.lpm"
for pair in "check-countermodel $tmp/hyp.lpm" "check-countermodel-assuming $tmp/plain.lpm"; do
  read -r mode artifact <<< "$pair"
  status=0
  "$tmp/flp1" "$mode" "$tmp/env" 1 "$hyp_source" < "$artifact" > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
  test "$status" = 3
  test ! -s "$tmp/rejected"
  grep -Fx COUNTERMODEL_REJECTED "$tmp/rejected.err"
done
# A universal hypothesis that implies the goal leaves no model.
"$tmp/flp1" countermodel-assuming "$tmp/env" 1 "ro da zo'u da cu blanu .i ko'e cu blanu" > "$tmp/hyp.txt"
diff -u <(printf "NO_COUNTERMODEL_WITHIN_BOUND\nASSUMING\t0..1\n") "$tmp/hyp.txt"
# Several hypotheses, quantified and relational statements: the search
# report and the independent recheck of its artifact must agree in full.
check_assuming() {
  local index=$1 source=$2 expected=$3
  "$tmp/flp1" countermodel-assuming "$tmp/env" "$index" "$source" > "$tmp/hyp.txt"
  diff -u <(printf '%b' "$expected") "$tmp/hyp.txt"
  "$tmp/flp1" countermodel-assuming-artifact "$tmp/env" "$index" "$source" > "$tmp/hyp.lpm"
  "$tmp/flp1" check-countermodel-assuming "$tmp/env" "$index" "$source" < "$tmp/hyp.lpm" > "$tmp/hyp-check.txt"
  diff -u <(printf "COUNTERMODEL_VERIFIED; RUST_MODEL_CHECKED; LEAN_NOT_RUN\n"; tail -n +2 "$tmp/hyp.txt") "$tmp/hyp-check.txt"
}
# Two hypotheses; the plain search would make the first one false.
check_assuming 2 "ko'a cu blanu .i ko'e cu xunre .i ko'e cu blanu" "REFUTED_WITH_MODEL\nASSUMING\t0..2\nA\t2\nB\t1\nko'a\t0\nko'e\t1\nko'i\t0\nblanu\t{0}\nprami\t{}\nxunre\t{1}\n"
"$tmp/flp1" countermodel "$tmp/env" 2 "ko'a cu blanu .i ko'e cu xunre .i ko'e cu blanu" > "$tmp/plain.txt"
grep -Fx $'blanu\t{}' "$tmp/plain.txt"
# Index 0 assumes nothing: the same model as the plain mode.
check_assuming 0 "ko'a cu blanu .i ko'e cu blanu" "REFUTED_WITH_MODEL\nASSUMING\t0..0\nA\t1\nB\t1\nko'a\t0\nko'e\t0\nko'i\t0\nblanu\t{}\nprami\t{}\nxunre\t{}\n"
"$tmp/flp1" countermodel "$tmp/env" 0 "ko'a cu blanu .i ko'e cu blanu" > "$tmp/plain.txt"
diff -u <(sed 2d "$tmp/hyp.txt") "$tmp/plain.txt"
check_assuming 1 "ro da zo'u da cu blanu .i ro da zo'u da cu xunre" "REFUTED_WITH_MODEL\nASSUMING\t0..1\nA\t1\nB\t1\nko'a\t0\nko'e\t0\nko'i\t0\nblanu\t{0}\nprami\t{}\nxunre\t{}\n"
check_assuming 1 "ko'a prami ko'i .i ro da zo'u da prami ko'i" "REFUTED_WITH_MODEL\nASSUMING\t0..1\nA\t2\nB\t1\nko'a\t0\nko'e\t0\nko'i\t0\nblanu\t{}\nprami\t{(0,0)}\nxunre\t{}\n"
# A hypothesis false in every model (every predicate holds of ko'a,
# including the empty one) makes the goal hold vacuously: no model, and
# the report still names the assumed statements.
"$tmp/flp1" countermodel-assuming "$tmp/env" 1 "ro bu'a zo'u ko'a cu bu'a .i ko'e cu blanu" > "$tmp/hyp.txt"
diff -u <(printf "NO_COUNTERMODEL_WITHIN_BOUND\nASSUMING\t0..1\n") "$tmp/hyp.txt"
"$tmp/flp1" countermodel "$tmp/env" 1 "ro bu'a zo'u ko'a cu bu'a .i ko'e cu blanu" > "$tmp/plain.txt"
grep -Fx REFUTED_WITH_MODEL "$tmp/plain.txt"
echo FLP1_COUNTERMODEL_HYPOTHESES_PASSED
# The proof audit fails closed, including an ostensibly successful process.
status=0
printf "%s\n" "'flpTheorem' depends on axioms: [sorryAx]" > "$tmp/fake"
audit 0 "$tmp/fake" || status=$?
test "$status" = 9
# Inject frontend process outcomes at the wrapper boundary, including a
# partial candidate. Failure must never release that candidate to stdout.
for pair in '1 5' '2 5' '3 3' '124 4' '137 4' '125 5' '126 5' '127 5' '101 5'; do
  read -r child expected <<< "$pair"
  (
    timeout() { printf 'partial candidate\n'; return "$child"; }
    status=0
    verify "$tmp/env" 0 unused > "$tmp/rejected" 2> "$tmp/rejected.err" || status=$?
    test "$status" = "$expected"
    test ! -s "$tmp/rejected"
  )
done
echo FLP1_INTEGRATION_PASSED
