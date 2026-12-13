set_option linter.defProp false
set_option warningAsError true
def poly : ∀ (A : Sort 1), A → A := fun (A : Sort 1) (x : A) => x
def atProp : Prop → Prop := poly Prop
def imp : Prop := ∀ P : Prop, P → P
def identity : imp := fun (P : Prop) (p : P) => p
def underBinder : ∀ (A : Sort 1), A → A :=
  fun (A : Sort 1) => (fun (B : Sort 1) (x : B) => x) A
def converted : atProp imp := identity
#print axioms poly
#print axioms atProp
#print axioms imp
#print axioms identity
#print axioms underBinder
#print axioms converted
