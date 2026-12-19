import Lean

/- Experimental reference-side IR, not a new Lojban grammar or Rust kernel. -/
namespace LojbanProof.Poly
open Lean

inductive ULevel where
  | zero
  | succ (u : ULevel)
  | max (u v : ULevel)
  | imax (u v : ULevel)
  | param (index : Nat)
  deriving Repr, BEq, ToJson, FromJson

inductive Ref where
  | eq | eval | constFn | onFun | nonempty | injective | nat | natSucc
  | funLike | add | addConstClass | semiconj | coe | hAdd | instHAdd
  deriving Repr, BEq, ToJson, FromJson

def Ref.name : Ref → Name
  | .eq => `Eq
  | .eval => `Function.eval
  | .constFn => `Function.const
  | .onFun => `Function.onFun
  | .nonempty => `Nonempty
  | .injective => `Function.Injective
  | .nat => `Nat
  | .natSucc => `Nat.succ
  | .funLike => `FunLike
  | .add => `Add
  | .addConstClass => `AddConstMapClass
  | .semiconj => `Function.Semiconj
  | .coe => `DFunLike.coe
  | .hAdd => `HAdd.hAdd
  | .instHAdd => `instHAdd

def Ref.ofName (n : Name) : Option Ref :=
  [Ref.eq, .eval, .constFn, .onFun, .nonempty, .injective, .nat, .natSucc,
   .funLike, .add, .addConstClass, .semiconj, .coe, .hAdd, .instHAdd].find? (fun r => r.name == n)

inductive Binding where
  | explicit | implicit | strictImplicit | instanceImplicit
  deriving Repr, BEq, ToJson, FromJson

def Binding.ofLean : BinderInfo → Binding
  | .default => .explicit
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instanceImplicit

def Binding.toLean : Binding → BinderInfo
  | .explicit => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instanceImplicit => .instImplicit

inductive Term where
  | sort (u : ULevel)
  | bound (index : Nat)
  | global (ref : Ref) (levels : List ULevel)
  | pi (binding : Binding) (domain body : Term)
  | lam (binding : Binding) (domain body : Term)
  | app (fn arg : Term)
  deriving Repr, BEq, ToJson, FromJson

abbrev Convert := StateT Nat (Except String)

def tick (depth : Nat) : Convert Unit := do
  if depth >= 96 || (← get) >= 4096 then throw "IR limit"
  modify (· + 1)

partial def encodeLevel (params : List Name) (u : Level) (depth : Nat) : Convert ULevel := do
  tick depth
  match u with
  | .zero => pure .zero
  | .succ x => return .succ (← encodeLevel params x (depth+1))
  | .max x y => return .max (← encodeLevel params x (depth+1)) (← encodeLevel params y (depth+1))
  | .imax x y => return .imax (← encodeLevel params x (depth+1)) (← encodeLevel params y (depth+1))
  | .param n =>
    let some i := params.idxOf? n | throw "unknown universe parameter"
    return .param i
  | .mvar _ => throw "universe metavariable"

partial def decodeLevel (params : List Name) (u : ULevel) (depth : Nat) : Convert Level := do
  tick depth
  match u with
  | .zero => pure .zero
  | .succ x => return .succ (← decodeLevel params x (depth+1))
  | .max x y => return .max (← decodeLevel params x (depth+1)) (← decodeLevel params y (depth+1))
  | .imax x y => return .imax (← decodeLevel params x (depth+1)) (← decodeLevel params y (depth+1))
  | .param i =>
    let some n := params[i]? | throw "universe index out of scope"
    return .param n

partial def encodeTerm (params : List Name) (e : Expr) (scope depth : Nat) : Convert Term := do
  tick depth
  match e with
  | .sort u => return .sort (← encodeLevel params u (depth+1))
  | .bvar i =>
    if i >= scope then throw "bound index out of scope"
    return .bound i
  | .const n us =>
    let some r := Ref.ofName n | throw s!"unsupported constant {n}"
    if us.length > 3 then throw "universe arity limit"
    return .global r (← us.mapM fun u => encodeLevel params u (depth+1))
  | .forallE _ d b bi =>
    return .pi (Binding.ofLean bi) (← encodeTerm params d scope (depth+1))
      (← encodeTerm params b (scope+1) (depth+1))
  | .lam _ d b bi =>
    return .lam (Binding.ofLean bi) (← encodeTerm params d scope (depth+1))
      (← encodeTerm params b (scope+1) (depth+1))
  | .app f a =>
    return .app (← encodeTerm params f scope (depth+1)) (← encodeTerm params a scope (depth+1))
  | _ => throw "unsupported expression constructor"

partial def decodeTerm (env : Environment) (params : List Name) (t : Term)
    (scope depth : Nat) : Convert Expr := do
  tick depth
  match t with
  | .sort u => return .sort (← decodeLevel params u (depth+1))
  | .bound i =>
    if i >= scope then throw "bound index out of scope"
    return .bvar i
  | .global r us =>
    let some info := env.find? r.name | throw "missing constant"
    if us.length != info.levelParams.length || us.length > 3 then throw "universe arity mismatch"
    return .const r.name (← us.mapM fun u => decodeLevel params u (depth+1))
  | .pi bi d b =>
    return .forallE `x (← decodeTerm env params d scope (depth+1))
      (← decodeTerm env params b (scope+1) (depth+1)) bi.toLean
  | .lam bi d b =>
    return .lam `x (← decodeTerm env params d scope (depth+1))
      (← decodeTerm env params b (scope+1) (depth+1)) bi.toLean
  | .app f a =>
    return .app (← decodeTerm env params f scope (depth+1))
      (← decodeTerm env params a scope (depth+1))

def checkParams (params : List Name) : Except String Unit := do
  if params.length > 16 || params.eraseDups.length != params.length then
    throw "invalid universe parameter list"

def encode (params : List Name) (e : Expr) : Except String Term := do
  checkParams params
  return (← (encodeTerm params e 0 0).run 0).1

def decode (env : Environment) (params : List Name) (t : Term) : Except String Expr := do
  checkParams params
  return (← (decodeTerm env params t 0 0).run 0).1

-- Serialize only an already bounded IR produced by encode. Not a parser
-- for arbitrary untrusted JSON; the Lean JSON decoder precedes IR bounds.
def roundtrip (env : Environment) (params : List Name) (e : Expr) : Except String (Expr × Nat) := do
  let term ← encode params e
  let text := (toJson term).compress
  let parsed ← Json.parse text
  let restored : Term ← fromJson? parsed
  if restored != term then throw "IR serialization mismatch"
  let result ← decode env params restored
  if (← encode params result) != term then throw "IR structural roundtrip mismatch"
  return (result, text.utf8ByteSize)

end LojbanProof.Poly
