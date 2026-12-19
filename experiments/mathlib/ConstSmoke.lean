import ConstWitness

open Lean Elab Command Meta LojbanProof.Poly
set_option debug.skipKernelTC false

theorem localInjection {α : Sort u} {β : Sort v} [Nonempty α] :
    Function.Injective (Function.const α : β → α → β) :=
  fun _ _ h => Nonempty.elim (inferInstance : Nonempty α) (fun x => congrFun h x)

theorem localSuccessor : Function.Injective Nat.succ := @Nat.succ.inj

run_cmd do
  liftTermElabM (checkSucc ``localSuccessor)
  liftTermElabM do
    let env ← getEnv
    -- Pred collapses 0 and 1. The successor proof cannot certify it.
    let changed := mkApp3 (mkConst ``Function.Injective [Level.one, Level.one])
      (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat.pred)
    unless ← isProp changed do throwError "ill-formed predecessor fixture"
    match Lean.Kernel.Environment.addDecl env.toKernelEnv (← getOptions) (.thmDecl {
        name := `LPSucc.pred, levelParams := [], type := changed, value := mkConst ``succWitness }) with
    | .error (.declTypeMismatch ..) => pure ()
    | _ => throwError "expected kernel type mismatch for predecessor"
    match encode [] changed with
    | .error "unsupported constant Nat.pred" => pure ()
    | _ => throwError "expected unsupported predecessor reference"
    match decode env [] (.global .natSucc [.zero]) with
    | .error "universe arity mismatch" => pure ()
    | _ => throwError "expected successor universe arity mismatch"
  liftTermElabM (checkConst ``localInjection)
  liftTermElabM do
    let some info := (← getEnv).find? ``localInjection | throwError "missing fixture"
    let .forallE a ta (.forallE b tb (.forallE _ _ body _) bi) ai := info.type
      | throwError "unexpected fixture"
    -- Drop the Nonempty premise. The remaining body does not use the instance.
    let changed := Expr.forallE a ta (.forallE b tb (body.lowerLooseBVars 1 1) bi) ai
    if changed.hasLooseBVars then throwError "open negative fixture"
    let proof ← constProof info.type
    let env ← getEnv
    match Lean.Kernel.Environment.addDecl env.toKernelEnv (← getOptions) (.thmDecl {
        name := `LPConst.noPremise, levelParams := info.levelParams,
        type := changed, value := proof }) with
    | .error (.declTypeMismatch ..) => pure ()
    | _ => throwError "expected kernel type mismatch without Nonempty"
  IO.println "LP_INJECTIONS_SMOKE_OK"
