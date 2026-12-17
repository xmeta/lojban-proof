import Mathlib.Logic.Function.Basic
import PolyIR
import ClosureAudit

open Lean Elab Command Meta LojbanProof.Poly LojbanProof
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024

def targets : Array Name :=
  #[`Function.eval_apply, `Function.const_def, `Function.onFun_apply, `Function.const_injective]

def recheck (n : Name) : TermElabM Json := do
  let env ← getEnv
  let some info := env.find? n | throwError "missing target"
  let .ok (restored, bytes) := roundtrip env info.levelParams info.type
    | throwError "IR roundtrip failed: {n}"
  unless !restored.hasMVar && !restored.hasFVar && !restored.hasLooseBVars do
    throwError "open reconstructed type"
  unless ← isDefEq info.type restored do throwError "type mismatch: {n}"
  let isEqGoal ← forallTelescope restored fun _ goal => pure (goal.isAppOfArity ``Eq 3)
  if !isEqGoal then
    -- No proof of the target statement is constructed. Submit the identity
    -- proof of `restored → original` instead: Lean's kernel then checks that
    -- the reconstructed type is well formed and converts to the original.
    let idProof ← withLocalDecl `x .default restored fun x => mkLambdaFVars #[x] x
    let fresh := Name.str `LojbanProofPolyRecheck n.toString
    Lean.addDecl (.thmDecl {
      name := fresh, levelParams := info.levelParams,
      type := Expr.forallE `x restored info.type .default, value := idProof })
    let axioms ← collectAxioms fresh
    unless axioms.isEmpty do throwError "unexpected conversion axioms"
    let .ok graph := visibleClosure ((← getEnv).setExporting false) fresh 4096 65536
      | throwError "conversion dependency graph failed"
    unless (forbiddenRefs graph targets).isEmpty do throwError "conversion dependency"
    return Json.mkObj [
      ("name", toJson n.toString),
      ("status", toJson "REFERENCE_IR_ROUNDTRIP"),
      ("level_parameters", toJson info.levelParams.length),
      ("ir_json_bytes", toJson bytes),
      ("visible_nodes", toJson graph.rows.size),
      ("axioms", namesJson axioms),
      ("lojban_conversion", toJson "NOT_RUN")]
  let proof ← forallTelescope restored fun xs goal => do
    let p ← mkEqRefl goal.getAppArgs[1]!
    unless ← isDefEq (← inferType p) goal do throwError "reflexivity mismatch"
    mkLambdaFVars xs p
  let proof ← instantiateMVars proof
  if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars || proof.hasSorry then
    throwError "open or sorry witness"
  let fresh := Name.str `LojbanProofPolyRecheck n.toString
  Lean.addDecl (.thmDecl {
    name := fresh, levelParams := info.levelParams,
    type := restored, value := proof })
  -- Also submit the same witness against the original exact type, not
  -- just a meta-level conversion result.
  Lean.addDecl (.thmDecl {
    name := Name.str fresh "original", levelParams := info.levelParams,
    type := info.type, value := proof })
  let axioms ← collectAxioms fresh
  unless axioms.isEmpty && (← collectAxioms (Name.str fresh "original")).isEmpty do
    throwError "unexpected axioms"
  let auditEnv := (← getEnv).setExporting false
  let .ok graph := visibleClosure auditEnv fresh 4096 65536
    | throwError "dependency graph failed"
  let .ok originalGraph := visibleClosure auditEnv (Name.str fresh "original") 4096 65536
    | throwError "original dependency graph failed"
  unless (forbiddenRefs graph targets).isEmpty &&
      (forbiddenRefs originalGraph targets).isEmpty do
    throwError "target dependency"
  return Json.mkObj [
    ("name", toJson n.toString),
    ("status", toJson "REFERENCE_IR_REPROVED"),
    ("level_parameters", toJson info.levelParams.length),
    ("ir_json_bytes", toJson bytes),
    ("visible_nodes", toJson graph.rows.size),
    ("axioms", namesJson axioms),
    ("lojban_conversion", toJson "NOT_RUN")]

run_cmd do
  for n in targets do
    let row ← liftTermElabM (recheck n)
    IO.println ("LP_POLY_IR " ++ row.compress)
