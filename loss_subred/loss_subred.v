Module Test1.
CoInductive I := C : I -> I.
CoFixpoint infty : I := C infty.
Definition unfold : infty = C infty :=
  match infty as x return match x with C n => x = C n end with
  | C n => eq_refl (C n)
  end.

Fail Definition nf_unfold : infty = C infty := Eval lazy in unfold.
End Test1.

Module Test2.
CoInductive I := C : I -> I.
CoFixpoint infty := C infty.

Definition unfold : infty = infty :=
  match infty as x return match x with C n => x = x end with
  | C n => eq_refl (C n)
  end.
Fail Definition nf_unfold : infty = infty := Eval lazy in unfold.
End Test2.