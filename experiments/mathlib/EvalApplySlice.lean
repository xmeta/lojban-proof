import Mathlib.Logic.Function.Basic
import PolyIR
import ClosureAudit

open Lean Elab Command Meta LojbanProof.Poly LojbanProof
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024

def runSlice (text : String) : TermElabM Json := do
  let env ← getEnv
  let some info := env.find? `Function.eval_apply | throwError "missing target"
  let parsed ← match Json.parse text with
    | .ok json => pure json
    | .error e => throwError "invalid slice term JSON: {e}"
  let term : Poly.Term ← match fromJson? parsed with
    | .ok t => pure t
    | .error e => throwError "invalid slice term JSON: {e}"
  let .ok restored := decode env info.levelParams term
    | throwError "cannot decode slice term"
  unless !restored.hasMVar && !restored.hasFVar && !restored.hasLooseBVars do
    throwError "open reconstructed type"
  unless ← isDefEq info.type restored do throwError "slice type mismatch"
  let .ok originalTerm := encode info.levelParams info.type
    | throwError "original encode failed"
  let exactIrMatch := originalTerm == term
  let proof ← forallTelescope restored fun xs goal => do
    unless goal.isAppOfArity ``Eq 3 do throwError "slice goal is not Eq"
    let p ← mkEqRefl goal.getAppArgs[1]!
    unless ← isDefEq (← inferType p) goal do throwError "reflexivity mismatch"
    mkLambdaFVars xs p
  let proof ← instantiateMVars proof
  if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars || proof.hasSorry then
    throwError "open or sorry proof"
  let fresh := `LojbanProofEvalApplySlice
  Lean.addDecl (.thmDecl {
    name := fresh, levelParams := info.levelParams,
    type := restored, value := proof })
  Lean.addDecl (.thmDecl {
    name := Name.str fresh "original", levelParams := info.levelParams,
    type := info.type, value := proof })
  let axioms ← collectAxioms fresh
  let originalAxioms ← collectAxioms (Name.str fresh "original")
  unless axioms.isEmpty && originalAxioms.isEmpty do throwError "unexpected axioms"
  let auditEnv := (← getEnv).setExporting false
  let .ok graph := visibleClosure auditEnv fresh 4096 65536
    | throwError "visible dependency graph failed"
  let .ok originalGraph := visibleClosure auditEnv (Name.str fresh "original") 4096 65536
    | throwError "original visible graph failed"
  unless (forbiddenRefs graph #[`Function.eval_apply]).isEmpty &&
      (forbiddenRefs originalGraph #[`Function.eval_apply]).isEmpty do
    throwError "target theorem referenced"
  return Json.mkObj [
    ("name", toJson "Function.eval_apply"),
    ("status", toJson "EXPERIMENTAL_SLICE_KERNEL_CHECKED"),
    ("lojban_conversion", toJson "NOT_RUN"),
    ("profile", toJson "eval-apply-minimal-v0"),
    ("level_parameters", toJson info.levelParams.length),
    ("ir_json_bytes", toJson text.utf8ByteSize),
    ("ir_exact_match", toJson exactIrMatch),
    ("visible_nodes", toJson graph.rows.size),
    ("axioms", namesJson axioms)]

run_cmd do
  let some path ← liftIO (IO.getEnv "LP_EVAL_APPLY_SLICE_TERM")
    | throwError "missing LP_EVAL_APPLY_SLICE_TERM"
  let text ← liftIO (IO.FS.readFile path)
  let row ← liftTermElabM (runSlice text)
  IO.println ("LP_EVAL_APPLY_SLICE " ++ row.compress)
