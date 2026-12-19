import Mathlib.Logic.Function.Basic
import ConstWitness

open Lean Elab Command LojbanProof.Poly
set_option debug.skipKernelTC false

run_cmd do
  liftTermElabM (checkConst ``Function.const_injective)
  IO.println "LP_CONST_MATHLIB_OK"
