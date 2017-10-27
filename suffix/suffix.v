Require Import Coq.Arith.Arith.
Require Import Coq.Arith.EqNat.
Require Import Coq.Lists.List.

Inductive suffix {A:Type} : list A -> list A -> Prop :=
| sfx_base l : suffix l l
| sfx_cons a l l' : suffix l l' -> suffix l (a::l').

Lemma suffix_len : forall {A:Type} (l1:list A) l2, 
  suffix l1 l2 -> length l1 <= length l2.
Proof.
  intros A l1 l2 H. induction H.
  - auto.
  - simpl. auto.
Qed.

Lemma suffix_nil : forall {A:Type} (l:list A),
  suffix nil l.
Proof.
  intros A l. induction l as [|h l'].
  - constructor.
  - constructor. assumption.
Qed.

Lemma suffix_sub_list:
  forall {A} (s2 s1 l: list A),
    suffix s1 l ->
    suffix s2 l ->
    (length s1 < length s2)%nat ->
    suffix s1 s2.
Proof.
  intros A s2 s1 l H. generalize s2 as s3.
  induction H.
  - intros s3 H H0.
    apply suffix_len in H. apply gt_not_le in H0. congruence.
  - intros s3 H0 H1. inversion H0; subst.
    + constructor. assumption.
    + apply IHsuffix with (s3:=s3); assumption.
Qed.


Definition suffix' (A:Type) (l1:list A) l2 := exists l, l2 = l ++ l1.

Lemma suffix_to_suffix' : forall {A:Type} l1 l2,
  suffix l1 l2 -> suffix' A l1 l2.
Proof.
  intros A l1 l2 H. induction H.
  - exists nil. reflexivity.
  - inversion IHsuffix; subst. simpl. exists (a::x).
    reflexivity.
Qed.


Lemma suffix'_to_suffix : forall {A:Type} (l:list A) l1 l2,
  l2 = l++l1 -> suffix l1 l2.
Proof.
  intros A l.
  induction l as [| h l'].
  - intros l1 l2 H. simpl in H. subst. constructor.
  - intros l1 l2 H. rewrite <- app_comm_cons in H. subst l2.
    constructor. apply IHl'. reflexivity.
Qed.
    

Theorem suffix'_sffuix_equiv : forall {A:Type} (l1:list A) l2,
    suffix l1 l2 <-> suffix' A l1 l2.
Proof.
  intros A l1 l2. split.
  - apply suffix_to_suffix'.
  - intro H. unfold suffix' in H. destruct H as [l H]. 
    eapply suffix'_to_suffix. apply H.
Qed.