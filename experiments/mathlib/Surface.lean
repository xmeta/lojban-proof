import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Basic
import ConstWitness

open Lean Elab Command Meta LojbanProof LojbanProof.Poly
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace Surface

def targets : Array Name := #[`Function.eval_apply, `Function.const_def,
  `Function.onFun_apply, `Function.const_injective, `Nat.succ_injective]

def witness (target : Name) (ty : Expr) : TermElabM Expr := do
  if target == `Function.const_injective then return ← constProof ty
  if target == `Nat.succ_injective then return mkConst ``succWitness
  forallTelescope ty fun xs goal => do
    unless goal.isAppOfArity ``Eq 3 do throwError "expected equality"
    let p ← mkEqRefl goal.getAppArgs[1]!
    unless ← isDefEq (← inferType p) goal do throwError "not reflexive"
    instantiateMVars (← mkLambdaFVars xs p)

def process (n : Name) (dir : Option String) : TermElabM Unit := do
  let env ← getEnv
  let some info := env.find? n | throwError "missing target"
  let .ok original := encode info.levelParams info.type | throwError "unsupported type"
  let some path := dir | do
    IO.println ("EXPORT " ++ (Json.mkObj [("name", toJson n.toString),
      ("term", toJson original), ("arity", toJson info.levelParams.length)]).compress)
    return
  let text ← IO.FS.readFile (System.FilePath.mk path / (n.toString ++ ".json"))
  let .ok term := (Json.parse text >>= fromJson? : Except String Poly.Term)
    | throwError "bad surface term"
  unless term == original do throwError "changed statement: {n}"
  let .ok ty := decode env info.levelParams term | throwError "decode failed"
  unless ← isDefEq ty info.type do throwError "type mismatch"
  let proof ← witness n ty
  if proof.hasMVar || proof.hasLooseBVars || proof.hasFVar || proof.hasSorry then
    throwError "invalid proof"
  let mut audits := #[]
  for (tag, t) in [("surface", ty), ("original", info.type)] do
    let name := Name.str (`Surface.Checked ++ n) tag
    Lean.addDecl (.thmDecl {
      name, levelParams := info.levelParams, type := t, value := proof })
    unless (← collectAxioms name).isEmpty do throwError "axioms"
    let .ok graph := visibleClosure ((← getEnv).setExporting false) name 4096 65536
      | throwError "audit failed"
    unless (forbiddenRefs graph targets).isEmpty do throwError "target dependency"
    audits := audits.push (graphJson graph)
  IO.println ("CHECK " ++ (Json.mkObj [("name", toJson n.toString),
    ("proof", toJson (toString proof)), ("graphs", Json.arr audits)]).compress)

run_cmd do
  let dir ← liftIO (IO.getEnv "LP_SURFACE_DIR")
  for n in targets do liftTermElabM (process n dir)

end Surface
