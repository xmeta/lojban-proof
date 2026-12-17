set_option debug.skipKernelTC false
set_option linter.checkUnivs false
def scopedId.{u} (A : Sort u) (x : A) : A := x
def scopedIMax.{u,v} : ∀ A : Sort (imax u v), A → A := scopedId.{imax u v}
universe u v
example : (∀ A : Sort u, A → A) := scopedId.{u+1}
example : (∀ A : Sort (imax u v), A → A) := scopedIMax.{v,u}
example : (∀ A : Prop, A → A) := scopedId.{u}
example (B : Sort v) (y : B) : B := scopedId.{u} B y
