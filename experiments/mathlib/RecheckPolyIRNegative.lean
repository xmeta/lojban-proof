import Mathlib.Logic.Function.Basic
import PolyIR

/- Negative tests for the four reference IR targets.

Each mutant is a decoded PolyIR type that differs from the original target
type. The identity conversion witness has type `restored → restored`; Lean's
kernel must reject it against `restored → mutant`. This checks rejection by
the kernel, not a proof of any mutated statement and not a Lojban conversion.
-/

open Lean Elab Command Meta LojbanProof.Poly

set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024

namespace LojbanProofPolyNegative

abbrev PTerm := LojbanProof.Poly.Term

def swapVarsAt (depth : Nat) : PTerm → PTerm
  | .bound i =>
      if i == depth then .bound (depth + 1)
      else if i == depth + 1 then .bound depth
      else .bound i
  | .sort u => .sort u
  | .global r ls => .global r ls
  | .pi b d body => .pi b (swapVarsAt depth d) (swapVarsAt (depth + 1) body)
  | .lam b d body => .lam b (swapVarsAt depth d) (swapVarsAt (depth + 1) body)
  | .app f a => .app (swapVarsAt depth f) (swapVarsAt depth a)

partial def dropVarAt (depth : Nat) : PTerm → Option PTerm
  | .bound i =>
      if i == depth then none
      else if i > depth then some (.bound (i - 1))
      else some (.bound i)
  | .sort u => some (.sort u)
  | .global r ls => some (.global r ls)
  | .pi b d body => do
      let d' ← dropVarAt depth d
      let body' ← dropVarAt (depth + 1) body
      pure (.pi b d' body')
  | .lam b d body => do
      let d' ← dropVarAt depth d
      let body' ← dropVarAt (depth + 1) body
      pure (.lam b d' body')
  | .app f a => do
      let f' ← dropVarAt depth f
      let a' ← dropVarAt depth a
      pure (.app f' a')

partial def shiftFreeUp (depth : Nat) : PTerm → PTerm
  | .bound i => if i ≥ depth then .bound (i + 1) else .bound i
  | .sort u => .sort u
  | .global r ls => .global r ls
  | .pi b d body => .pi b (shiftFreeUp depth d) (shiftFreeUp (depth + 1) body)
  | .lam b d body => .lam b (shiftFreeUp depth d) (shiftFreeUp (depth + 1) body)
  | .app f a => .app (shiftFreeUp depth f) (shiftFreeUp depth a)

partial def swapAtDepth : Nat → PTerm → Option PTerm
  | 0, .pi b1 d1 (.pi b2 d2 body) => do
      let d2' ← dropVarAt 0 d2
      let d1' := shiftFreeUp 0 d1
      some (.pi b2 d2' (.pi b1 d1' (swapVarsAt 0 body)))
  | n + 1, .pi b d body =>
      (swapAtDepth n body).map fun body' => .pi b d body'
  | _, _ => none

def dropInstanceBinder : PTerm → Option PTerm
  | .pi b1 d1 (.pi b2 d2 (.pi .instanceImplicit _ body)) =>
      (dropVarAt 0 body).map fun body' =>
        .pi b1 d1 (.pi b2 d2 body')
  | _ => none

partial def shrinkAnyPi : PTerm → Option PTerm
  | .pi _ _ body => some body
  | .lam b d body =>
      match shrinkAnyPi d with
      | some d' => some (.lam b d' body)
      | none => (shrinkAnyPi body).map fun body' => .lam b d body'
  | .app f a =>
      match shrinkAnyPi f with
      | some f' => some (.app f' a)
      | none => (shrinkAnyPi a).map fun a' => .app f a'
  | _ => none

partial def shrinkQuantifierScope (t : PTerm) : Option PTerm :=
  match t with
  | .pi b d body =>
      match shrinkAnyPi d with
      | some d' => some (.pi b d' body)
      | none =>
          match body with
          | .pi _ _ _ =>
              (shrinkQuantifierScope body).map fun body' => .pi b d body'
          | _ =>
              (shrinkAnyPi body).map fun body' => .pi b d body'
  | _ => shrinkAnyPi t

def splitApp : PTerm → PTerm × List PTerm
  | .app f a =>
      let (head, args) := splitApp f
      (head, args ++ [a])
  | term => (term, [])

def mkApps (head : PTerm) (args : List PTerm) : PTerm :=
  args.foldl .app head

partial def rewriteFirst (rewrite : PTerm → Option PTerm)
    (term : PTerm) : Option PTerm :=
  match rewrite term with
  | some result => some result
  | none =>
      match term with
      | .pi b d body =>
          match rewriteFirst rewrite d with
          | some d' => some (.pi b d' body)
          | none => (rewriteFirst rewrite body).map fun body' =>
            .pi b d body'
      | .lam b d body =>
          match rewriteFirst rewrite d with
          | some d' => some (.lam b d' body)
          | none => (rewriteFirst rewrite body).map fun body' =>
            .lam b d body'
      | .app f a =>
          match rewriteFirst rewrite f with
          | some f' => some (.app f' a)
          | none => (rewriteFirst rewrite a).map fun a' => .app f a'
      | _ => none

def swapLastTwoArgsOf (ref : Ref) : PTerm → Option PTerm :=
  rewriteFirst fun term =>
    let (head, args) := splitApp term
    match head with
    | .global r ls =>
        if r == ref then
          match args.reverse with
          | last :: prev :: rest =>
              some (mkApps (.global r ls)
                (rest.reverse ++ [last, prev]))
          | _ => none
        else none
    | _ => none

partial def changeGlobalLevels (ref : Ref)
    (change : List ULevel → Option (List ULevel)) : PTerm → Option PTerm
  | .global r ls =>
      if r == ref then (change ls).map fun ls' => .global r ls'
      else none
  | .pi b d body =>
      match changeGlobalLevels ref change d with
      | some d' => some (.pi b d' body)
      | none => (changeGlobalLevels ref change body).map fun body' =>
        .pi b d body'
  | .lam b d body =>
      match changeGlobalLevels ref change d with
      | some d' => some (.lam b d' body)
      | none => (changeGlobalLevels ref change body).map fun body' =>
        .lam b d body'
  | .app f a =>
      match changeGlobalLevels ref change f with
      | some f' => some (.app f' a)
      | none => (changeGlobalLevels ref change a).map fun a' => .app f a'
  | _ => none

def specializeFirstSort : PTerm → Option PTerm
  | .pi b (.sort (.param _)) body => some (.pi b (.sort .zero) body)
  | _ => none

def swapEvalLevels : List ULevel → Option (List ULevel)
  | [.param 0, .param 1] => some [.param 1, .param 0]
  | _ => none

def swapConstLevels : List ULevel → Option (List ULevel)
  | [a, b] => some [b, a]
  | _ => none

def swapOnFunLevels : List ULevel → Option (List ULevel)
  | [a, b, c] => some [b, a, c]
  | _ => none

def changeInjectiveLevel : List ULevel → Option (List ULevel)
  | [.param 1, rest] => some [.param 0, rest]
  | _ => none

def mutantsFor (n : Name) (base : PTerm) : TermElabM (List (String × PTerm)) := do
  let req (label : String) (value : Option PTerm) : TermElabM (String × PTerm) := do
    match value with
    | some term => pure (label, term)
    | none => throwError "mutation {label} did not apply to {n}"
  match n with
  | `Function.eval_apply => do
      let binderSwap ← req "binder_swap" (swapAtDepth 1 base)
      let scopeShrink ← req "quantifier_scope_shrink" (shrinkQuantifierScope base)
      let argumentSwap ← req "argument_swap" (swapLastTwoArgsOf .eval base)
      let specialization ← req "target_specialization" (specializeFirstSort base)
      let universeChange ← req "universe_argument_change"
        (changeGlobalLevels .eval swapEvalLevels base)
      pure [binderSwap, scopeShrink, argumentSwap, specialization, universeChange]
  | `Function.const_def => do
      let binderSwap ← req "binder_swap" (swapAtDepth 0 base)
      let scopeShrink ← req "quantifier_scope_shrink" (shrinkQuantifierScope base)
      let argumentSwap ← req "argument_swap"
        (swapLastTwoArgsOf .constFn base)
      let specialization ← req "target_specialization" (specializeFirstSort base)
      let universeChange ← req "universe_argument_change"
        (changeGlobalLevels .constFn swapConstLevels base)
      pure [binderSwap, scopeShrink, argumentSwap, specialization, universeChange]
  | `Function.onFun_apply => do
      let binderSwap ← req "binder_swap" (swapAtDepth 0 base)
      let scopeShrink ← req "quantifier_scope_shrink" (shrinkQuantifierScope base)
      let argumentSwap ← req "argument_swap"
        (swapLastTwoArgsOf .onFun base)
      let specialization ← req "target_specialization" (specializeFirstSort base)
      let universeChange ← req "universe_argument_change"
        (changeGlobalLevels .onFun swapOnFunLevels base)
      pure [binderSwap, scopeShrink, argumentSwap, specialization, universeChange]
  | `Function.const_injective => do
      let binderSwap ← req "binder_swap" (swapAtDepth 0 base)
      let scopeShrink ← req "quantifier_scope_shrink" (shrinkQuantifierScope base)
      let assumptionRemoval ← req "typeclass_assumption_removal"
        (dropInstanceBinder base)
      let argumentSwap ← req "argument_swap"
        (swapLastTwoArgsOf .constFn base)
      let specialization ← req "target_specialization" (specializeFirstSort base)
      let universeChange ← req "universe_argument_change"
        (changeGlobalLevels .injective changeInjectiveLevel base)
      pure [binderSwap, scopeShrink, assumptionRemoval, argumentSwap,
            specialization, universeChange]
  | _ => throwError "unexpected target {n}"

-- Only typed kernel diagnostics count. Resource exhaustion, unknown
-- declarations, malformed open expressions, and generic/internal errors
-- fail the experiment instead of satisfying a negative test.
def rejectionReason : Lean.Kernel.Exception → Option String
  | .declTypeMismatch .. => some "declTypeMismatch"
  | .funExpected .. => some "funExpected"
  | .typeExpected .. => some "typeExpected"
  | .letTypeMismatch .. => some "letTypeMismatch"
  | .exprTypeMismatch .. => some "exprTypeMismatch"
  | .appTypeMismatch .. => some "appTypeMismatch"
  | .thmTypeIsNotProp .. => some "thmTypeIsNotProp"
  | _ => none

def requireRejection (n : Name) (label : String)
    (e : Lean.Kernel.Exception) : TermElabM String :=
  match rejectionReason e with
  | some reason => pure reason
  | none => throwError "unexpected kernel exception for {n}/{label}; not a negative-test success"

def checkTarget (n : Name) : TermElabM (List Json) := do
  let env ← getEnv
  let some info := env.find? n | throwError "missing target {n}"
  let .ok base := encode info.levelParams info.type
    | throwError "encode failed for {n}"
  let .ok restored := decode env info.levelParams base
    | throwError "decode failed for {n}"
  unless !restored.hasMVar && !restored.hasFVar && !restored.hasLooseBVars do
    throwError "open reconstructed type for {n}"
  let witness := Expr.lam `x restored (.bvar 0) .default
  let opts ← getOptions
  let kernelEnv := env.toKernelEnv
  let goodType ← mkArrow restored info.type
  match Lean.Kernel.Environment.addDecl kernelEnv opts (.thmDecl {
      name := Name.mkSimple s!"LojbanProofPolyNegativeGood_{n}",
      levelParams := info.levelParams, type := goodType, value := witness }) with
  | .error _ => throwError "positive conversion witness rejected for {n}"
  | .ok _ => pure ()

  let control := Json.mkObj [
    ("target", toJson n.toString),
    ("mutation", toJson "identity_control"),
    ("status", toJson "LEAN_KERNEL_ACCEPTED"),
    ("category", toJson "POSITIVE_CONTROL"),
    ("reason", toJson "none"),
    ("lojban_conversion", toJson "NOT_RUN")]
  let mutants ← mutantsFor n base
  let mut rows : List Json := [control]
  for (label, mutant) in mutants do
    if mutant == base then
      throwError "mutation {label} did not change target {n}"
    let bad ← match decode env info.levelParams mutant with
      | .ok bad => pure bad
      | .error e => throwError "mutated IR failed to decode for {n}/{label}: {e}"
    let badType ← mkArrow restored bad
    let declName := Name.mkSimple s!"LojbanProofPolyNegativeBad_{n}_{label}"
    -- Check the mutated arrow's well-formedness separately, using a
    -- scratch axiom declaration. Its returned environment is discarded;
    -- the proof test always uses the original kernelEnv, not the scratch
    -- environment. No axiom is added to the live environment.
    let typeResult := Lean.Kernel.Environment.addDecl kernelEnv opts (.axiomDecl {
      name := Name.mkSimple s!"LojbanProofPolyNegativeType_{n}_{label}",
      levelParams := info.levelParams, type := badType, isUnsafe := false })
    let (category, typeReason) ← match typeResult with
      | .ok _ => pure ("WELL_TYPED", "none")
      | .error e => do
        let reason ← requireRejection n (label ++ "/type") e
        unless ["funExpected", "typeExpected", "letTypeMismatch", "exprTypeMismatch",
            "appTypeMismatch"].contains reason do
          throwError "unexpected type-check category for {n}/{label}: {reason}"
        pure ("ILL_TYPED", reason)
    let reason ← match Lean.Kernel.Environment.addDecl kernelEnv opts (.thmDecl {
        name := declName, levelParams := info.levelParams,
        type := badType, value := witness }) with
      | .ok _ => throwError "Lean kernel accepted mutated type {n}/{label}"
      | .error e => requireRejection n label e
    let finalCategory ←
      if category == "ILL_TYPED" then do
        unless reason == typeReason do
          throwError "inconsistent type rejection for {n}/{label}: {typeReason} vs {reason}"
        pure "ILL_TYPED"
      else if reason == "declTypeMismatch" then pure "WELL_TYPED_NONCONVERTIBLE"
      else if reason == "thmTypeIsNotProp" then pure "WELL_TYPED_NON_PROP"
      else throwError "unexpected identity rejection for {n}/{label}: {reason}"
    rows := rows ++ [Json.mkObj [
      ("target", toJson n.toString),
      ("mutation", toJson label),
      ("status", toJson "LEAN_KERNEL_REJECTED"),
      ("category", toJson finalCategory),
      ("reason", toJson reason),
      ("lojban_conversion", toJson "NOT_RUN")]]
  pure rows

end LojbanProofPolyNegative

open LojbanProofPolyNegative

run_cmd do
  let mut rows : List Json := []
  for n in #[`Function.eval_apply, `Function.const_def,
      `Function.onFun_apply, `Function.const_injective] do
    let targetRows ← liftTermElabM (checkTarget n)
    rows := rows ++ targetRows
  for row in rows do
    IO.println ("LP_POLY_IR_NEGATIVE " ++ row.compress)
  IO.println ("LP_POLY_IR_NEGATIVE_OK " ++ toString (rows.length - 4))
