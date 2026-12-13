def selfSort : Sort 1 := Sort 1
def wrong : ∀ P Q : Prop, P → Q := fun (P Q : Prop) (p : P) => p
def wrongArg : Prop := (fun (P : Prop) => P) Prop
