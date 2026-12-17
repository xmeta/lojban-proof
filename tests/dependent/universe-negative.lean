set_option debug.skipKernelTC false
universe u v
example (A : Sort u) (x : A) : x = x := x
example : Sort (max (u+1) u) := ∀ A : Sort u, A
example (A : Sort u) (m : A → Sort v) (x y : A) (p : x = y) (h : m y) : m y := Eq.rec (motive := fun z _ => m z) h p
example (A : Sort u) (m : A → Sort v) (x y : A) (p : x = y) (h : m x) : m x := Eq.rec (motive := fun z _ => m z) h p
