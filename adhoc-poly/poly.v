From Stdlib Require Import Lia.

Inductive nat_or_bool: Type -> Prop :=
| is_nat_type  : nat_or_bool nat
| is_bool_type : nat_or_bool bool.

Definition is_even (n:nat) : Prop :=
  exists x, 2*x = n.

Definition is_true (n:bool) : Prop :=
  n = true.

Lemma nat_or_bool_prop: forall (T:Type), 
    nat_or_bool T -> exists (t:T) (P: T -> Prop), P t.
Proof.
  induction 1.
  - exists 2,is_even. red. exists 1. lia.
  - exists true, is_true. red. auto.
Qed.
