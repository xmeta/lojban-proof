#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
lean=(timeout -k 5s 120s elan run leanprover/lean4:v4.35.0 lean)
"${lean[@]}" --version
cargo test --locked --offline --test dependent
"${lean[@]}" tests/dependent/positive.lean > "$tmp/positive" 2>&1 || { cat "$tmp/positive"; exit 1; }
cat "$tmp/positive"
for name in poly atProp imp identity underBinder converted; do
    printf "'%s' does not depend on any axioms\n" "$name"
done > "$tmp/expected"
diff -u "$tmp/expected" "$tmp/positive"
# Explicit postulates: Lean's axiom report must match trust::audit
# assumptions in tests/trust.rs (parameter A, axiom a).
cargo test --locked --offline --test trust
"${lean[@]}" tests/dependent/axioms.lean > "$tmp/axioms" 2>&1 || { cat "$tmp/axioms"; exit 1; }
cat "$tmp/axioms"
cat > "$tmp/expected-axioms" <<'END'
'idA' depends on axioms: [A]
'lem' depends on axioms: [A, a]
'thm' depends on axioms: [A, a]
'closed' does not depend on any axioms
END
diff -u "$tmp/expected-axioms" "$tmp/axioms"

status=0
"${lean[@]}" tests/dependent/negative.lean > "$tmp/negative" 2>&1 || status=$?
cat "$tmp/negative"
test "$status" = 1
test "$(grep -c 'error:' "$tmp/negative")" = 3
for line in 1 2 3; do
    grep -Ei "^tests/dependent/negative\.lean:$line:[0-9]+: error: (application )?type mismatch" "$tmp/negative"
done

# Compare the exact set of rejected lines, including the impredicative cases.
cargo run --locked --offline --quiet --example dependent_matrix > "$tmp/matrix.tsv"
test "$(wc -l < "$tmp/matrix.tsv")" = 80
cut -f2 "$tmp/matrix.tsv" > "$tmp/Matrix.lean"
awk '$1 == "mismatch" { print NR }' "$tmp/matrix.tsv" > "$tmp/rust"
test "$(wc -l < "$tmp/rust")" = 64
status=0
"${lean[@]}" "$tmp/Matrix.lean" > "$tmp/matrix.log" 2>&1 || status=$?
test "$status" = 1
test "$(grep -c 'error:' "$tmp/matrix.log")" = 64
sed -nE 's/^.*Matrix\.lean:([0-9]+):[0-9]+: error: Type mismatch.*$/\1/p' "$tmp/matrix.log" | sort -n > "$tmp/lean"
diff -u "$tmp/rust" "$tmp/lean"
echo 'Universe matrix agrees on 16 accepted and 64 rejected declarations'

# lp0 is the type, lp1 specializes elimination to one concrete constructor tree.
cargo test --locked --offline --test inductive
for family in Nat Bool List Option Product Sum; do
    cargo run --locked --offline --quiet --example inductive_signature -- "$family" > "$tmp/$family.lean"
    "${lean[@]}" "$tmp/$family.lean" > "$tmp/signature.log" 2>&1 || { cat "$tmp/signature.log"; exit 1; }
    diff -u <(printf "%s\n" "'lp0' does not depend on any axioms" "'lp1' does not depend on any axioms") "$tmp/signature.log"
done

cargo test --locked --offline --test structural
cargo run --quiet --locked --offline --example structural_matrix > "$tmp/Structural.lean"
test "$(grep -c '^example :' "$tmp/Structural.lean")" = 48
"${lean[@]}" "$tmp/Structural.lean"


# Paired native Eq/Refl tests: actual Lean kernel and empty axiom reports.
cargo test --locked --offline --test equality
"${lean[@]}" tests/dependent/equality-positive.lean > "$tmp/eq-positive" 2>&1 || { cat "$tmp/eq-positive"; exit 1; }
for name in eqRefl eqSpecial eqBeta eqProof eqWeakening; do
    printf "'%s' does not depend on any axioms\n" "$name"
done > "$tmp/eq-expected"
diff -u "$tmp/eq-expected" "$tmp/eq-positive"
status=0
"${lean[@]}" tests/dependent/equality-negative.lean > "$tmp/eq-negative" 2>&1 || status=$?
test "$status" = 1
test "$(grep -c 'error:' "$tmp/eq-negative")" = 3
for line in 2 3 4; do
    grep -Ei "^tests/dependent/equality-negative\.lean:$line:[0-9]+: error: (application )?type mismatch" "$tmp/eq-negative"
done
echo NATIVE_EQUALITY_LEAN_COMPARISON_PASSED


cargo test --locked --offline --test equality_transport
"${lean[@]}" tests/dependent/transport-positive.lean > "$tmp/transport-positive" 2>&1 || { cat "$tmp/transport-positive"; exit 1; }
for name in transportFamily transportSym transportTrans transportBeta transportSubst; do
    printf "'%s' does not depend on any axioms\n" "$name"
done > "$tmp/transport-expected"
diff -u "$tmp/transport-expected" "$tmp/transport-positive"
status=0
"${lean[@]}" tests/dependent/transport-negative.lean > "$tmp/transport-negative" 2>&1 || status=$?
test "$status" = 1
test "$(grep -c 'error:' "$tmp/transport-negative")" = 3
for line in 2 3 4; do
    grep -Ei "^tests/dependent/transport-negative\.lean:$line:[0-9]+: error: (application )?type mismatch" "$tmp/transport-negative"
done
echo NATIVE_TRANSPORT_LEAN_COMPARISON_PASSED

# Symbolic universes: check the same polymorphic examples without fixing u,v.
cargo test --locked --offline --test universe
"${lean[@]}" tests/dependent/universe-positive.lean > "$tmp/universe-positive" 2>&1 || { cat "$tmp/universe-positive"; exit 1; }
for name in symId symRefl symMax symPi symTransport; do
    printf "'%s' does not depend on any axioms\n" "$name"
done > "$tmp/universe-expected"
diff -u "$tmp/universe-expected" "$tmp/universe-positive"
status=0
"${lean[@]}" tests/dependent/universe-negative.lean > "$tmp/universe-negative" 2>&1 || status=$?
test "$status" = 1
test "$(grep -c 'error:' "$tmp/universe-negative")" = 4
for line in 3 4 5 6; do
    grep -Ei "^tests/dependent/universe-negative\.lean:$line:[0-9]+: error: (application )?type mismatch" "$tmp/universe-negative"
done
echo SYMBOLIC_UNIVERSE_LEAN_COMPARISON_PASSED


# Explicit declaration-local level instantiation, compared without
# specializing the Lean examples to a finite set of universe values.
cargo test --locked --offline --test polymorphic
"${lean[@]}" tests/dependent/polymorphic-positive.lean > "$tmp/poly-positive" 2>&1 || { cat "$tmp/poly-positive"; exit 1; }
for name in scopedEval scopedEvalApply scopedId scopedZero scopedSucc scopedMax scopedIMax scopedSwap scopedNestedZero scopedBoth; do
    printf "'%s' does not depend on any axioms\n" "$name"
done > "$tmp/poly-expected"
diff -u "$tmp/poly-expected" "$tmp/poly-positive"
status=0
"${lean[@]}" tests/dependent/polymorphic-negative.lean > "$tmp/poly-negative" 2>&1 || status=$?
test "$status" = 1
test "$(grep -c 'error:' "$tmp/poly-negative")" = 4
for line in 6 7 8 9; do
    grep -Ei "^tests/dependent/polymorphic-negative\.lean:$line:[0-9]+: error: (application )?type mismatch" "$tmp/poly-negative"
done
echo DECLARATION_POLYMORPHISM_LEAN_COMPARISON_PASSED
