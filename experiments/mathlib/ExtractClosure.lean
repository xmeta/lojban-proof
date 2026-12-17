import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Defs
import ClosureAudit

open Lean Elab Command LojbanProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 1024

def fixedNames : List Name :=
  [`AddConstMap, `AddConstMapClass, `AddConstMapClass.semiconj,
   `AddConstMapClass.map_const, `AddConstMapClass.map_const_add,
   `AddConstMapClass.map_add_nsmul, `AddConstMapClass.map_sub_const,
   `AddConstMapClass.map_add_zsmul, `Function.eval_apply,
   `Function.const_def, `Function.const_injective, `Function.onFun_apply,
   `Nat.succ_injective, `Nat.pow_left_injective, `Nat.set_induction,
   `inv_mul_cancel, `mul_inv_cancel, `inv_mul_cancel_left,
   `mul_div_cancel_right]

run_cmd do
  let env := (← getEnv).setExporting false
  for n in fixedNames do
    let axioms ← collectAxioms n
    let graph := match visibleClosure env n 4096 65536 with
      | .ok g => Json.mkObj [
          ("status", toJson "VISIBLE_GRAPH"),
          ("graph", graphJson g),
          ("axioms_agree", toJson (graphAxioms g == sortedNames axioms))]
      | .error .limit => Json.mkObj [("status", toJson "LIMIT")]
      | .error (.missing m) => Json.mkObj [
          ("status", toJson "MISSING"),
          ("missing", toJson m.toString)]
    IO.println ("LP_CLOSURE " ++ (Json.mkObj [
      ("name", toJson n.toString),
      ("lean_axioms", namesJson axioms),
      ("result", graph)]).compress)
