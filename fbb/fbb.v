(** Example from Coq Discourse *)

Lemma fbb: forall f (b:bool), 
    f (f b) <> f b -> f (f (f b)) = f b.
Proof.
  intros f b H.
  destruct (f (f b)) eqn:EQ1; destruct (f b) eqn:EQ2; try congruence.
  - destruct b; try congruence.
  - destruct b; try congruence.
Qed.  

