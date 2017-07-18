(* Example showing how the dependent induction tactic works *)
Require Import Coq.Program.Equality.

Lemma tst : forall x y n, x <= y -> x = S n -> y = 1 -> n = 0.
Proof.
  intros x y n H. generalize n. induction H.
  - intros. subst x. inversion H0. reflexivity.
  - intros. inversion H1. rename n0 into n'. subst. inversion H.
Qed.

Lemma le_minus : forall n:nat, n < 1 -> n = 0.
Proof.
  intros n H. dependent induction H.
  reflexivity.
  inversion H.
Qed.
