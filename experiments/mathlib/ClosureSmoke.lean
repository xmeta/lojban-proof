import ClosureAudit

open Lean Elab Command LojbanProof

axiom auditAssumption : True
theorem auditTarget : True := auditAssumption
theorem auditAlias : True := auditTarget
theorem auditCandidate : True := auditAlias
theorem auditIndependent : True := True.intro

run_cmd do
  let env := (← getEnv).setExporting false
  let checked (n : Name) : CommandElabM DependencyGraph := match visibleClosure env n 4096 65536 with
    | .ok g => pure g
    | .error e => throwError "unexpected graph failure: {repr e}"
  let g ← checked `auditCandidate
  unless forbiddenRefs g #[`auditTarget] == #[`auditTarget] do
    throwError "transitive alias not detected"
  unless graphAxioms g == #[`auditAssumption] do
    throwError "axiom not detected"
  unless graphAxioms g == (← collectAxioms `auditCandidate) do
    throwError "Lean axiom report differs"
  let independent ← checked `auditIndependent
  unless (forbiddenRefs independent #[`auditTarget]).isEmpty &&
      (graphAxioms independent).isEmpty do
    throwError "independent proof misclassified"
  let cycle ← checked `Nat
  unless cycle.rows.any (fun r => r.name == `Nat.succ) &&
      cycle.rows.any (fun r => r.name == `Nat) do
    throwError "inductive constructor closure missing"
  let repeated ← checked `auditCandidate
  unless (graphJson repeated).compress == (graphJson g).compress do
    throwError "non-deterministic graph"
  match visibleClosure env `auditCandidate g.rows.size g.edgeCount with
  | .ok exact => unless exact.rows.size == g.rows.size do throwError "exact cap"
  | .error e => throwError "exact cap failed: {repr e}"
  for (nodes, edges) in [(g.rows.size - 1, g.edgeCount), (g.rows.size, g.edgeCount - 1), (0, 0)] do
    match visibleClosure env `auditCandidate nodes edges with
    | .error .limit => pure ()
    | _ => throwError "budget not enforced"
  match visibleClosure env `auditDoesNotExist 4096 65536 with
  | .error (.missing n) => unless n == `auditDoesNotExist do throwError "missing name mismatch"
  | _ => throwError "unknown name accepted"
  IO.println ("LP_CLOSURE " ++ (Json.mkObj [
    ("name", toJson "auditCandidate"),
    ("lean_axioms", namesJson (← collectAxioms `auditCandidate)),
    ("result", Json.mkObj [
      ("status", toJson "VISIBLE_GRAPH"),
      ("graph", graphJson g),
      ("axioms_agree", toJson true)])]).compress)
  IO.println "LP_CLOSURE_SMOKE_OK"
