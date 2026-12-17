import PolyIR

open Lean Elab Command Meta LojbanProof.Poly
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

universe u v
theorem polySmoke {α : Sort (max u v)} (x : α) : x = x := rfl

def checkIR (n : Name) : TermElabM Unit := do
  let env ← getEnv
  let some info := env.find? n | throwError "missing smoke"
  let .ok (restored, bytes) := roundtrip env info.levelParams info.type
    | throwError "roundtrip failed"
  unless bytes > 0 && !restored.hasMVar && !restored.hasFVar && !restored.hasLooseBVars do
    throwError "open reconstructed type"
  unless ← isDefEq info.type restored do throwError "type mismatch"
  let proof ← forallTelescope restored fun xs goal => do
    unless goal.isAppOfArity ``Eq 3 do throwError "expected Eq"
    let p ← mkEqRefl goal.getAppArgs[1]!
    unless ← isDefEq (← inferType p) goal do throwError "proof type mismatch"
    mkLambdaFVars xs p
  let proof ← instantiateMVars proof
  Lean.addDecl (.thmDecl {
    name := `polySmokeRechecked, levelParams := info.levelParams,
    type := restored, value := proof })
  unless (← collectAxioms `polySmokeRechecked).isEmpty do throwError "unexpected axioms"
  -- A changed universe binder must not compare equal.
  let .ok term := encode info.levelParams info.type | throwError "encode failed"
  let .pi bi (.sort _) body := term | throwError "expected universe binder"
  let .ok narrowed := decode env info.levelParams (.pi bi (.sort .zero) body)
    | throwError "narrowed decode failed"
  if ← isDefEq info.type narrowed then throwError "narrowed type accepted"
  -- The identity conversion witness must pass kernel checking, and a
  -- nonconvertible target type must be rejected by the kernel.
  let witness := Expr.lam `x restored (.bvar 0) .default
  let opts ← getOptions
  let env ← getEnv
  let okType ← mkArrow restored info.type
  match Lean.Kernel.Environment.addDecl env.toKernelEnv opts (.thmDecl {
      name := `polySmokeConvert, levelParams := info.levelParams,
      type := okType, value := witness }) with
  | .error _ => throwError "identity conversion witness rejected"
  | .ok _ => pure ()
  let badType ← mkArrow restored narrowed
  match Lean.Kernel.Environment.addDecl env.toKernelEnv opts (.thmDecl {
      name := `polySmokeBadConvert, levelParams := info.levelParams,
      type := badType, value := witness }) with
  | .error _ => pure ()
  | .ok _ => throwError "nonconvertible roundtrip witness accepted"
  for bad in [Term.bound 0, .sort (.param 16), .global .eq [], .global .nonempty [],
      .global .injective [.param 0], .global .injective [.param 0, .param 0, .param 1],
      .pi .explicit (.sort .zero) (.bound 1)] do
    match decode env info.levelParams bad with
    | .error _ => pure ()
    | .ok _ => throwError "bad IR accepted"
  -- New allowlisted constants decode with their exact universe arity.
  let params2 := [`u, `v]
  let .ok nonempty := decode env params2 (.global .nonempty [.param 0])
    | throwError "nonempty decode failed"
  unless nonempty == Expr.const `Nonempty [.param `u] do
    throwError "nonempty decode changed"
  let .ok injective := decode env params2 (.global .injective [.param 0, .succ (.param 1)])
    | throwError "injective decode failed"
  unless injective == Expr.const `Function.Injective [.param `u, .succ (.param `v)] do
    throwError "injective decode changed"
  let .ok nonemptyTerm := encode params2 (.const `Nonempty [.param `u])
    | throwError "nonempty encode failed"
  unless nonemptyTerm == Term.global .nonempty [.param 0] do
    throwError "nonempty encode changed"
  let .ok injectiveTerm := encode params2 (.const `Function.Injective [.param `u, .param `v])
    | throwError "injective encode failed"
  unless injectiveTerm == Term.global .injective [.param 0, .param 1] do
    throwError "injective encode changed"
  for bad in [Expr.const `True [], .sort (.param `unknown), .bvar 0] do
    match encode info.levelParams bad with
    | .error _ => pure ()
    | .ok _ => throwError "bad source expression accepted"
  let params := [`u, `v]
  let levels := Level.imax (.param `u) (.max (.succ (.param `v)) .zero)
  let .ok t := encode params (.sort levels) | throwError "level encode failed"
  let expected := Term.sort (.imax (.param 0) (.max (.succ (.param 1)) .zero))
  unless t == expected do throwError "level algebra changed"
  let .ok back := decode env params t | throwError "level decode failed"
  unless back == Expr.sort levels do throwError "level roundtrip changed"
  match decode env [`u, `u] (.sort (.param 0)) with
  | .error _ => pure ()
  | .ok _ => throwError "duplicate universe parameters accepted"
  let biTest := Expr.forallE `a (.sort .zero) (.bvar 0) .strictImplicit
  let .ok biTerm := encode [] biTest | throwError "binder encode failed"
  unless biTerm == Term.pi .strictImplicit (.sort .zero) (.bound 0) do
    throwError "binder annotation changed"
  let instTest := Expr.forallE `a (.sort .zero) (.bvar 0) .instImplicit
  let .ok instTerm := encode [] instTest | throwError "instance binder encode failed"
  unless instTerm == Term.pi .instanceImplicit (.sort .zero) (.bound 0) do
    throwError "instance binder annotation changed"
  let lamTest := Expr.lam `a (.sort .zero) (.bvar 0) .implicit
  let .ok lamTerm := encode [] lamTest | throwError "lambda encode failed"
  unless lamTerm == Term.lam .implicit (.sort .zero) (.bound 0) do
    throwError "lambda binder annotation changed"
  let mut deep := Term.sort .zero
  for _ in [:100] do deep := .app deep (.sort .zero)
  match decode env [] deep with
  | .error _ => pure ()
  | .ok _ => throwError "depth limit not enforced"
  let mut deepExpr := Expr.sort .zero
  for _ in [:100] do deepExpr := .app deepExpr (.sort .zero)
  match encode [] deepExpr with
  | .error _ => pure ()
  | .ok _ => throwError "encode depth limit not enforced"
  let unsupported := Expr.lit (.natVal 0)
  match encode [] unsupported with
  | .error _ => pure ()
  | .ok _ => throwError "unsupported constructor accepted"

run_cmd do
  liftTermElabM (checkIR `polySmoke)
  IO.println "LP_POLY_IR_SMOKE_OK"
