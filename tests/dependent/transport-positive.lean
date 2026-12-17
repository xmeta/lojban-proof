set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option linter.defProp false
theorem transportSym (A : Type) (x y : A) (p : x = y) : y = x :=
  Eq.rec (motive := fun z _ => z = x) (Eq.refl x) p
theorem transportTrans (A : Type) (x y z : A) (p : x = y) (q : y = z) : x = z :=
  Eq.rec (motive := fun w _ => x = w) p q
def transportQ : Prop := ∀ p : Prop, p
def transportEq : transportQ = transportQ := Eq.refl transportQ
theorem transportBeta :
    (Eq.rec (motive := fun (_ : Prop) _ => Prop) transportQ transportEq) = transportQ :=
  Eq.refl transportQ
theorem transportSubst :
    ((fun (x : Prop) => Eq.rec (motive := fun (_ : Prop) _ => Prop) x (Eq.refl x)) transportQ) = transportQ :=
  Eq.refl transportQ
def transportFamily (A : Type) (m : A → Type) (x y : A) (p : x = y) (h : m x) : m y :=
  Eq.rec (motive := fun z _ => m z) h p
#print axioms transportFamily
#print axioms transportSym
#print axioms transportTrans
#print axioms transportBeta
#print axioms transportSubst
