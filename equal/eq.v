Inductive Id {X:Type} (x:X) : X -> Type :=
| id_refl : Id x x.

Definition subst {X:Type} (P: X -> Prop) (x x': X) (eq:Id x x') (px: P x) : (P x') :=
  match eq with
  | id_refl _ => px
  end.

Theorem id_rep: 
  forall (n1 n2:nat) (P:nat -> Prop), Id n1 n2 -> P n1 -> P n2.
Proof.
  intros. eapply subst; eauto.
Qed.

Inductive Id' {X:Type} : X -> X -> Type :=
| id_refl' : forall x, Id' x x.

Theorem subst': forall (X:Type) (T:X -> Type) (x x': X) (eq:Id' x x'), Id' (T x) (T x').
Proof.
  intros X T x x' eq. inversion eq.
  constructor.
Qed.

Theorem subst'': forall (X:Type) (P:X -> Prop) (x x': X) (eq:Id' x x'), P x -> P x'.
Proof.
  intros X T x x' eq. inversion eq.
  auto.
Qed.
