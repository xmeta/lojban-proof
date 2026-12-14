import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Defs
import Lean

open Lean Elab Command Meta

set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024

def candidateNames : List Name :=
  [`AddConstMap, `AddConstMapClass, `AddConstMapClass.semiconj,
   `AddConstMapClass.map_const, `AddConstMapClass.map_const_add,
   `AddConstMapClass.map_add_nsmul, `AddConstMapClass.map_sub_const,
   `AddConstMapClass.map_add_zsmul, `Function.eval_apply,
   `Function.const_def, `Function.const_injective, `Function.onFun_apply,
   `Nat.succ_injective, `Nat.pow_left_injective, `Nat.set_induction,
   `inv_mul_cancel, `mul_inv_cancel, `inv_mul_cancel_left,
   `mul_div_cancel_right]

def nameList (xs : Array Name) : Json := toJson (xs.map Name.toString)

-- This is an independently constructed reflexivity proof of the *original*
-- elaborated type. It is not a Lojban translation or a Rust proof.
def reproveReflexive (original : Name) (info : ConstantInfo) : TermElabM Json := do
  let proof ← forallTelescope info.type fun xs goal => do
    unless goal.isAppOfArity ``Eq 3 do
      throwError "expected equality"
    let p ← mkEqRefl goal.getAppArgs[1]!
    unless ← isDefEq (← inferType p) goal do
      throwError "reflexivity type mismatch"
    mkLambdaFVars xs p
  let proof ← instantiateMVars proof
  let deps := proof.getUsedConstants
  if deps.contains original || proof.hasMVar || proof.hasFVar || proof.hasSorry then
    throwError "unexpected dependency, open expression or sorry"
  let fresh := Name.str `LojbanProofRecheck original.toString
  Lean.addDecl (.thmDecl {
    name := fresh, levelParams := info.levelParams, type := info.type, value := proof })
  let axioms ← collectAxioms fresh
  unless axioms.isEmpty do
    throwError "unexpected axiom in reconstructed reflexivity proof"
  return Json.mkObj [
    ("status", toJson "LEAN_REPROVED_ORIGINAL_TYPE"),
    ("proof_constants", nameList deps),
    ("proof_repr_utf8_bytes", toJson (reprStr proof).utf8ByteSize),
    ("axioms", nameList axioms)]

run_cmd do
  for n in candidateNames do
    let some info := (← getEnv).find? n
      | throwError "fixed declaration not found: {n}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .inductInfo _ => "inductive"
      | _ => "other"
    let type := info.type
    let value := info.value? (allowOpaque := true)
    let axioms ← collectAxioms n
    let reproof ←
      if [`Function.eval_apply, `Function.const_def, `Function.onFun_apply].contains n then
        liftTermElabM (reproveReflexive n info)
      else
        pure (Json.mkObj [("status", toJson "NOT_RUN")])
    let row := Json.mkObj [
      ("name", toJson n.toString),
      ("kind", toJson kind),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_repr", toJson (reprStr type)),
      ("type_constants", nameList type.getUsedConstants),
      ("value_present", toJson value.isSome),
      ("value_constants", nameList (value.map Expr.getUsedConstants |>.getD #[])),
      ("original_axioms", nameList axioms),
      ("reference_reproof", reproof)]
    IO.println ("LP_EXTRACT " ++ row.compress)
