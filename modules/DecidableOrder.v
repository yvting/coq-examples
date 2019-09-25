Require Import Utf8.
Require Import Arith.
Require Import NArith.

Module Type Sig.
  Parameter A : Type.
  Parameter le : A -> A -> Prop.
  Infix "≤" := le : order_scope.
  Open Scope order_scope.
  Axiom le_refl : ∀ x, x ≤ x.
  Axiom le_antisym : ∀ x y, x ≤ y -> y ≤ x -> x = y.
  Axiom le_trans : ∀ x y z, x ≤ y -> y ≤ z -> x ≤ z.
  Axiom le_total : ∀ x y, {x ≤ y} + {y ≤ x}.
  Parameter le_dec : ∀ x y, {x ≤ y} +{~ x ≤ y}.
End Sig.


Module Min (Ord : Sig).
  Import Ord.
  Hint Resolve le_refl.

  Definition min a b : A := if (le_dec a b) then a else b.

  Lemma case_min : ∀ P : A -> Type, ∀ x y, (x ≤ y -> P x) -> (y ≤ x -> P y) -> P (min x y).
  Proof.
    intros.
    unfold min.
    destruct (le_dec x y).
    tauto.
    destruct (le_total x y).
    absurd (le x y); assumption.
    tauto.
  Qed.

  Lemma min_glb : ∀ x y z, z ≤ x -> z ≤ y -> z ≤ min x y.
  Proof.
    intros.
    apply case_min; tauto.
  Qed.

  Lemma min_sym : ∀ x y, min x y = min y x.
  Proof.
    intros.
    set (H:=le_antisym).
    do 2 apply case_min; auto.
  Qed.

  Lemma min_left : ∀ x y, min x y ≤ x.
  Proof.
    intros.
    apply case_min; auto.
  Qed.

  Lemma min_right : ∀ x y, min x y ≤ y.
  Proof.
    intros.
    apply case_min; auto.
  Qed.
End Min.


Module Dual (Ord : Sig) <: Sig.
  Definition A := Ord.A.
  Definition le a b : Prop := Ord.le b a.

  Infix "≤" := le : order_scope.
  Open Scope order_scope.

  Definition le_refl := Ord.le_refl.

  Lemma le_antisym : ∀ x y, x ≤ y -> y ≤ x -> x=y.
  Proof.
    unfold le.
    set (H:=Ord.le_antisym).
    auto.
  Qed.

  Lemma le_trans : ∀ x y z, x ≤ y -> y ≤ z -> x ≤ z.
  Proof.
    unfold le.
    intuition.
    apply Ord.le_trans with y; assumption.
  Qed.

  Lemma le_total : ∀ x y, {x ≤ y} + {y ≤ x}.
  Proof.
    unfold le.
    set (H:=Ord.le_total).
    auto.
  Defined.

  Definition le_dec : ∀ x y, {x ≤ y} + {¬x ≤ y}.
    unfold le.
    set (H:=Ord.le_dec).
    auto.
  Defined.
End Dual.

Module Max (Ord : Sig).
  Import Ord.
  Module DualOrd := Dual Ord.
  Module Max := Min DualOrd.
  Definition max := Max.min.
  Definition case_max
    : ∀ P : A -> Type, ∀ x y, (y ≤ x -> P x) -> (x ≤ y -> P y) -> P (max x y)
    := Max.case_min.
  Definition max_lub : ∀ x y z, x ≤ z -> y ≤ z -> max x y ≤ z := Max.min_glb.
  Definition max_sym : ∀ x y, max x y = max y x := Max.min_sym.
  Definition max_left : ∀ x y, x ≤ (max x y) := Max.min_left.
  Definition max_right : ∀ x y, y ≤ (max x y) := Max.min_right.
End Max.


Module MinMax (Ord : Sig).
  Export Ord.
  Module MinOrd := Min Ord.
  Export MinOrd.
  Module MaxOrd := Max Ord.
  Export MaxOrd.
End MinMax.


Module NatSig : Sig.
  Definition A := nat.
  Definition le := le.

  Lemma le_refl : ∀ x, x ≤ x.
    intros. auto.
  Qed.

  Lemma le_antisym : ∀ x y, x ≤ y -> y ≤ x -> x = y.
    intros x y H H0. 
    apply Nat.le_antisymm; auto.
  Qed.

  Lemma le_trans : ∀ x y z, x ≤ y -> y ≤ z -> x ≤ z.
    apply Nat.le_trans.
  Qed.

  Definition le_total : ∀ x y, {x ≤ y} + {y ≤ x}.
    intros.
    generalize (le_ge_dec x y).
    destruct 1; auto. 
  Qed.

  Lemma le_dec : ∀ x y, {x ≤ y} +{~ x ≤ y}.
    apply le_dec.
  Qed.

End NatSig.

Module P := MinMax NatSig.

Import P.
