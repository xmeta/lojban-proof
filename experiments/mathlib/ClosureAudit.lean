import Lean

/- Bounded graph of references visible in a Lean environment.
   This is a diagnostic dependency audit, not a translation or kernel. -/
namespace LojbanProof
open Lean

structure DependencyRow where
  name : Name
  typeRefs : Array Name
  valueRefs : Array Name
  constructorRefs : Array Name
  hasValue : Bool
  isAxiom : Bool
  deriving Inhabited

inductive AuditError where
  | limit
  | missing (name : Name)
  deriving Repr

structure DependencyGraph where
  rows : Array DependencyRow
  edgeCount : Nat
  deriving Inhabited

def sortedNames (xs : Array Name) : Array Name :=
  xs.qsort Name.lt

def rowFor (info : ConstantInfo) : DependencyRow :=
  let value := info.value? (allowOpaque := true)
  { name := info.name
    typeRefs := sortedNames info.type.getUsedConstants
    valueRefs := sortedNames (value.map Expr.getUsedConstants |>.getD #[])
    constructorRefs := match info with
      | .inductInfo v => sortedNames v.ctors.toArray
      | _ => #[]
    hasValue := value.isSome
    isAxiom := match info with
      | .axiomInfo _ => true
      | _ => false }

/-- Each reachable name is queued at most once, including the root.
    Edges count references by category; cycles terminate.
    Never accept a partial graph as complete. -/
def visibleClosure (env : Environment) (root : Name)
    (maxNodes maxEdges : Nat) : Except AuditError DependencyGraph := do
  if maxNodes == 0 then throw .limit
  let mut queue := #[root]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut rows := #[]
  let mut edges := 0
  let mut cursor := 0
  while cursor < queue.size do
    let name := queue[cursor]!
    cursor := cursor + 1
    let some info := env.find? name | throw (.missing name)
    let row := rowFor info
    let refs := row.typeRefs ++ row.valueRefs ++ row.constructorRefs
    if edges + refs.size > maxEdges then throw .limit
    edges := edges + refs.size
    for ref in refs do
      if !seen.contains ref then
        if queue.size >= maxNodes then throw .limit
        seen := seen.insert ref
        queue := queue.push ref
    rows := rows.push row
  return { rows, edgeCount := edges }

def graphAxioms (g : DependencyGraph) : Array Name :=
  sortedNames ((g.rows.filter (·.isAxiom)).map (·.name))

/-- A reachable forbidden declaration includes aliases through visible
    type/value references. This does not detect arbitrary semantic equivalence. -/
def forbiddenRefs (g : DependencyGraph) (forbidden : Array Name) : Array Name :=
  sortedNames ((g.rows.filter fun r => forbidden.contains r.name).map (·.name))

def namesJson (xs : Array Name) : Json := toJson (xs.map Name.toString)

def graphJson (g : DependencyGraph) : Json :=
  Json.mkObj [
    ("nodes", toJson g.rows.size),
    ("edges", toJson g.edgeCount),
    ("visible_axioms", namesJson (graphAxioms g)),
    ("rows", toJson (g.rows.map fun row => Json.mkObj [
      ("name", toJson row.name.toString),
      ("type_refs", namesJson row.typeRefs),
      ("value_refs", namesJson row.valueRefs),
      ("constructor_refs", namesJson row.constructorRefs),
      ("has_value", toJson row.hasValue),
      ("is_axiom", toJson row.isAxiom)]))]

end LojbanProof
