Record Rat : Set := 
  mkRat {
      sign   : bool;
      top  : nat;
      bottom : nat;
      Rat_bottom_cond : 0 <> bottom;
      Rat_irred_cond :
        forall (x y z:nat), x*y = top /\ x*z = bottom -> x=1
    }.

Require Import Arith.

Theorem one_two_irred:
  forall x y z:nat, x*y = 1 /\ x*z = 2 -> x=1.
Proof.
  intros. destruct H.
  destruct x as [|x'].
  - (* x = 0 *) 
    simpl in H. inversion H.
  - (* x = S x' *)
    destruct x' as [|x''].
    + (* x' = 0 (i.e. x = 1) *)
      simpl in H. reflexivity.
    + (* x' = S x'' *)
      simpl in H. simpl in H0.
      destruct y as [| y'].
      * rewrite Nat.mul_comm in H. simpl in H. inversion H.
      * simpl in H. inversion H.
        rewrite <- plus_Snm_nSm in H. simpl in H. inversion H.
Qed.

Definition half := mkRat true 1 2 (O_S 1) one_two_irred.

Check half.

Eval compute in half.(top).
Eval compute in half.(bottom).
Eval compute in half.(Rat_bottom_cond).


Record point := 
  mkpoint { x: nat; y:nat }.

Definition a := mkpoint 1 2.

Definition b := {| x := 2; y := 3 |}.

Check b.

Eval compute in
    match b with
      | {| y := S n |} => n
      | _ => 0
    end.