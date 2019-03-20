CoInductive I := C : I -> I.
CoFixpoint infty : I := C infty.
Definition unfold : infty = C infty :=
  match infty as x return match x with C n => x = C n end with
  | C n => eq_refl (C n)
  end.

Definition nf_unfold : infty = C infty := Eval lazy in unfold.
