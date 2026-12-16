set_option linter.defProp false
set_option warningAsError true
-- In the same order as the environment in tests/trust.rs.
axiom A : Prop
axiom a : A
def idA : A → A := fun x => x
def lem : A := a
def thm : A := idA lem
def closed : ∀ P : Prop, P → P := fun _ x => x
#print axioms idA
#print axioms lem
#print axioms thm
#print axioms closed
