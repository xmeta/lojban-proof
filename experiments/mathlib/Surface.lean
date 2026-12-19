import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.AddConstMap.Basic
import ConstWitness

open Lean Elab Command Meta LojbanProof LojbanProof.Poly
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace Surface

def targets : Array Name := #[`Function.eval_apply, `Function.const_def,
  `Function.onFun_apply, `Function.const_injective, `Nat.succ_injective,
  `AddConstMapClass.semiconj]

-- Project the law directly from the supplied dictionary. No instance search.
def projectLaw (ty : Expr) : TermElabM Expr := do
  forallTelescope ty fun xs goal => do
    unless xs.size == 10 && goal.isAppOf ``Function.Semiconj do
      throwError "unexpected semiconjugacy telescope"
    let mut levels := []
    for x in xs[:3] do
      let .sort (.succ u) ← inferType x | throwError "expected Type parameter"
      levels := levels ++ [u]
    let law := mkConst ``AddConstMapClass.map_add_const levels
    let applyLaw := fun addG addH => mkAppN law
      #[xs[0]!, xs[1]!, xs[2]!, addG, addH, xs[4]!, xs[5]!, xs[3]!, xs[8]!, xs[9]!]
    let p := applyLaw xs[6]! xs[7]!
    unless ← isDefEq (← inferType p) goal do throwError "projection mismatch"
    let bad ← mkLambdaFVars xs (applyLaw xs[7]! xs[6]!)
    let env ← getEnv
    let some info := env.find? ``AddConstMapClass.semiconj | throwError "missing target"
    match Lean.Kernel.Environment.addDecl env.toKernelEnv (← getOptions) (.thmDecl {
        name := `Surface.BadDictionary, levelParams := info.levelParams,
        type := ty, value := bad }) with
    | .error (.appTypeMismatch ..) => pure ()
    | _ => throwError "expected kernel rejection of swapped addition dictionaries"
    mkLambdaFVars xs p

def witness (target : Name) (ty : Expr) : TermElabM Expr := do
  if target == `AddConstMapClass.semiconj then return ← projectLaw ty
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
  let original ← match encode info.levelParams info.type with
    | .ok t => pure t
    | .error msg => throwError "{n}: {msg}"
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
