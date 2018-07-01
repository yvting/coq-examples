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
