import ConstWitness

open Lean Elab Command Meta LojbanProof.Poly
set_option debug.skipKernelTC false

theorem localInjection {α : Sort u} {β : Sort v} [Nonempty α] :
    Function.Injective (Function.const α : β → α → β) :=
  fun _ _ h => Nonempty.elim (inferInstance : Nonempty α) (fun x => congrFun h x)

run_cmd do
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
  IO.println "LP_CONST_SMOKE_OK"
