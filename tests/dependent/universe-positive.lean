set_option debug.skipKernelTC false
set_option linter.defProp false
set_option linter.checkUnivs false
set_option linter.unusedVariables false
universe u v
def symId (A : Sort u) (x : A) : A := x
def symRefl (A : Sort u) (x : A) : x = x := Eq.refl x
def symMax : Sort (max v u + 1) := Sort (max u v)
def symPi : Sort (imax (u+1) u) := ∀ A : Sort u, A
def symTransport (A : Sort u) (m : A → Sort v) (x y : A) (p : x = y) (h : m x) : m y :=
  Eq.rec (motive := fun z _ => m z) h p
#print axioms symId
#print axioms symRefl
#print axioms symMax
#print axioms symPi
#print axioms symTransport
