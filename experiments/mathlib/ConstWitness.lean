import PolyIR
import ClosureAudit

namespace LojbanProof.Poly
open Lean Elab Meta

-- Eliminate Nonempty into a proposition. No choice or function extensionality.
theorem constWitness {α : Sort u} {β : Sort v} [h : Nonempty α]
    {a b : β} (e : (fun _ : α => a) = (fun _ : α => b)) : a = b :=
  Nonempty.elim h (fun x => congrArg (fun f : α → β => f x) e)

-- Read the universe levels from the binder types, independently of the
-- order in which the declaration lists its universe parameters.
def constProof (goal : Expr) : MetaM Expr := do
  let .forallE _ (.sort u) (.forallE _ (.sort v) _ _) _ := goal
    | throwError "expected two sort parameters"
  let proof := mkConst ``constWitness [u, v]
  unless ← isDefEq (← inferType proof) goal do throwError "constant injection mismatch"
  return proof

theorem succWitness : Function.Injective Nat.succ :=
  fun _ _ h => congrArg Nat.pred h

def checkInjection (target root : Name) (makeProof : Expr → MetaM Expr) : TermElabM Unit := do
  let env ← getEnv
  let some info := env.find? target | throwError "missing injection theorem"
  let .ok (restored, _) := roundtrip env info.levelParams info.type
    | throwError "injection IR roundtrip failed"
  unless ← isDefEq restored info.type do throwError "injection type mismatch"
  let proof ← makeProof restored
  for (name, ty) in [(root ++ `restored, restored), (root ++ `original, info.type)] do
    Lean.addDecl (.thmDecl {
      name, levelParams := info.levelParams, type := ty, value := proof })
    unless (← collectAxioms name).isEmpty do throwError "unexpected injection axioms"
    let .ok graph := visibleClosure ((← getEnv).setExporting false) name 4096 65536
      | throwError "injection audit failed"
    unless (forbiddenRefs graph #[target, `Nat.succ_injective, `Function.const_injective, `Function.eval_apply,
        `Function.const_def, `Function.onFun_apply]).isEmpty do
      throwError "forbidden injection dependency"

def checkConst (target : Name) : TermElabM Unit :=
  checkInjection target `LPConst constProof

def checkSucc (target : Name) : TermElabM Unit :=
  checkInjection target `LPSucc fun _ => pure (mkConst ``succWitness)

end LojbanProof.Poly
