Require Import Lists.List Omega.

Set Implicit Arguments.

Import ListNotations.
Open Scope list_scope.

(** * An example of well-founded induction *)

(** ** Well-founded ordering based on lengths of lists *)

Section LST_LEN_ORD.

Variable A: Type.

Definition lst_len_ord: list A -> list A -> Prop := 
  fun l1 l2 => length l1 < length l2.

Lemma llord_well_founded_aux: 
  forall n l, length l <= n -> Acc lst_len_ord l.
Proof.
  induction n; simpl; intros; constructor.
  - assert (LZ: length l = 0) by omega.
    rewrite length_zero_iff_nil in LZ. subst.
    intros y LO. red in LO. simpl in LO. omega.
  - intros y LO. red in LO.
    assert (LE: length y <= n) by omega.
    auto.
Qed.

Lemma llord_well_founded: well_founded lst_len_ord.
Proof.
  red. intros. apply llord_well_founded_aux with (length a).
  auto.
Qed.

End LST_LEN_ORD.

(** ** Use well-founded induction to prove that 
    for any distinct a, b and l, a :: l <> l :: b *)
Section DEQ.

Variable A : Type.

Variable a b: A.
Hypothesis ab_neq: a <> b.

Lemma distinct_head_tail_list_neq_aux: forall l, 
  a :: l <> l ++ [b].

Lemma distinct_head_tail_list_neq: forall l,
  a :: l <> l ++ [b].
Proof.
  apply (Fix (@llord_well_founded A)).
  intros x H.
  intro EQ.
  destruct x as [|y x'].
  - simpl in EQ. congruence.
  - simpl in EQ. inversion EQ; subst.
    apply H with x'; auto. 
    red. simpl. omega.
Qed.