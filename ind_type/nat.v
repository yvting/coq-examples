Inductive mynat: Type :=
| zero : mynat
| succ : mynat -> mynat.

Definition f_succ (n: mynat) : Prop :=
  match n with
  | zero => False
  | succ _ => True
  end.

Definition mynat_succ_zero_neq: forall (n:mynat), 
    succ n = zero -> False :=
  fun n (E: succ n = zero) =>
    @eq_ind mynat (succ n) f_succ I zero E.

Definition f_inj (m n: mynat) : Prop :=
  match n with 
  | zero => False
  | succ n' => m = n'
  end.

Definition mynat_inj: forall (n1 n2: mynat),
    succ n1 = succ n2 -> n1 = n2 :=
  fun (n1 n2: mynat) (E: succ n1 = succ n2) =>
    let P := f_inj n1 in
    @eq_ind mynat (succ n1) P eq_refl (succ n2) E.
