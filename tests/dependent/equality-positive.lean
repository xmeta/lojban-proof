set_option debug.skipKernelTC false
set_option linter.unusedVariables false
theorem eqRefl (A : Type) (x : A) : x = x := Eq.refl x
def eqQ : Prop := ∀ p : Prop, p
theorem eqSpecial : eqQ = eqQ := eqRefl Prop eqQ
theorem eqBeta : ((fun p : Prop => p) eqQ) = eqQ := Eq.refl eqQ
theorem eqProof : eqSpecial = Eq.refl eqQ := Eq.refl (Eq.refl eqQ)
theorem eqWeakening (A : Type) (x : A) (h : x = x) (y : A) : x = x := h
#print axioms eqRefl
#print axioms eqSpecial
#print axioms eqBeta
#print axioms eqProof
#print axioms eqWeakening
