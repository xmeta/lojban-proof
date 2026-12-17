set_option debug.skipKernelTC false
set_option linter.defProp false
set_option linter.checkUnivs false
set_option linter.unusedVariables false

def scopedId.{u} (A : Sort u) (x : A) : A := x
def scopedZero : ∀ A : Prop, A → A := scopedId.{0}
def scopedSucc.{u} : ∀ A : Sort (u+1), A → A := scopedId.{u+1}
def scopedMax.{u,v} : ∀ A : Sort (max u v), A → A := scopedId.{max u v}
def scopedIMax.{u,v} : ∀ A : Sort (imax u v), A → A := scopedId.{imax u v}
def scopedSwap.{u,v} : ∀ A : Sort (imax v u), A → A := scopedIMax.{v,u}
def scopedNestedZero : ∀ A : Prop, A → A := scopedIMax.{1,0}
def scopedBoth.{u,v} (A : Sort u) (B : Sort v) (x : A) (y : B)
    (_ : scopedId.{u} A x = x) : scopedId.{v} B y = y := Eq.refl y

def scopedEval.{u,v} (A : Sort u) (B : A → Sort v) (x : A) (f : ∀ y : A, B y) : B x :=
  f x
theorem scopedEvalApply.{u,v} (A : Sort u) (B : A → Sort v) (x : A) (f : ∀ y : A, B y) :
    scopedEval.{u,v} A B x f = f x := Eq.refl (f x)

#print axioms scopedEval
#print axioms scopedEvalApply
#print axioms scopedId
#print axioms scopedZero
#print axioms scopedSucc
#print axioms scopedMax
#print axioms scopedIMax
#print axioms scopedSwap
#print axioms scopedNestedZero
#print axioms scopedBoth
