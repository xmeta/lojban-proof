set_option debug.skipKernelTC false
example (A : Type) (x y : A) : x = y := Eq.refl y
example (A B : Type) (x : A) (y : B) : Prop := @Eq A x y
example (A : Type) (x : A) : x = x := x
