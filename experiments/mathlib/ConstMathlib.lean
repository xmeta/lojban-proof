import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Basic
import ConstWitness

open Lean Elab Command LojbanProof.Poly
set_option debug.skipKernelTC false

run_cmd do
  liftTermElabM (checkConst ``Function.const_injective)
  liftTermElabM (checkSucc ``Nat.succ_injective)
  IO.println "LP_INJECTIONS_MATHLIB_OK"
