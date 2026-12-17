set_option debug.skipKernelTC false
example (A B : Type) (x y : A) (p : x = y) (m : B → Prop) (h : True) : Prop := @Eq.rec A x (fun z _ => m z) h y p
example (A : Type) (x y : A) (p : x = y) (m : A → Prop) (h : m y) : m y := Eq.rec (motive := fun z _ => m z) h p
example (A : Type) (x y : A) (p : x = y) (m : A → Prop) (h : m x) : m x := Eq.rec (motive := fun z _ => m z) h p
