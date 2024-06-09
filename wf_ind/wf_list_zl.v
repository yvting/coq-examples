From Coq Require Import RelationClasses List.

Section X.

Context {T : Type} {rel: T -> T -> Prop} {WF: well_founded rel}.

Definition G := list T.

Inductive order : G -> G -> Prop :=
| order_intro: forall a1 a2 hd tl,
    rel a1 a2 ->
    order (hd ++ (a1 :: tl)) (hd ++ (a2 :: tl)).

(** RL(n) solution*)
Inductive order_n : nat -> G -> G -> Prop :=
|rln_intro : forall n l1 l2 a1 a2 hd tl,
    length l1 = n -> rel a1 a2 ->
    l1 = hd ++ (a1 :: tl) -> l2 = hd ++ (a2 :: tl) ->
    order_n n l1 l2.

(** The hand-written proof implemented here *)
Lemma order_n_wf: forall n,
    well_founded (order_n n).
Proof.
  induction n.
  - red. intros. constructor. intros. inversion H; subst.
    destruct hd; simpl in H0; inversion H0.
  - red. destruct a.
    constructor. intros. inversion H; subst. destruct hd; inversion H3.
    rename a into l. rename t into a.
    revert a l.
    induction a using (well_founded_induction WF).
    set (Q := fun l => Acc (order_n (S n)) (a::l)).
    apply well_founded_induction with (R:= (order_n n))(P:=Q). auto.
    intros. unfold Q. unfold Q in H0.
    constructor. intros. inversion H1;subst. destruct hd; simpl in *.
    + inversion H5; subst. apply H. auto.
    + inversion H5; subst. apply H0. econstructor; eauto.
Qed.

(** A little bit more work to derive WF for the general order *)
Lemma acc_by_length : forall n l, length l = n ->
                             Acc (order_n n) l -> Acc order l.
Proof.
  intros. induction H0.
  constructor. intros.
  apply H1. inversion H2;subst. econstructor; eauto.
  rewrite !app_length. reflexivity.
  inversion H2; subst. rewrite !app_length. reflexivity.
Qed.

Lemma well_founded_order' : forall n l, length l = n -> Acc order l.
Proof.
  intros. eapply acc_by_length; eauto. apply order_n_wf.
Qed.

Theorem wf_order: well_founded order.
Proof. red. intros.  eapply well_founded_order'; eauto. Qed.

(** Liang's solution *)
Inductive order1 : G -> G -> Prop :=
| rel1: forall h1 h2 t,
    rel h1 h2 -> order1 (h1::t) (h2::t)
| rel2: forall h t1 t2,
    order1 t1 t2 -> order1 (h::t1) (h::t2).


Lemma wf_order1: well_founded order1.
Proof.
  red. induction a.
     - constructor; intros. inversion H; subst.
     - revert a a0 IHa.
       induction a using (well_founded_induction WF).
       (* intros. induction IHa. *)
       apply Acc_ind. intros.
       constructor. intros.
       inversion H2; subst.
       + apply H. auto. constructor. auto.
       + apply H1. auto.
Qed.

Lemma order_order1: forall l1 l2, order l1 l2 -> order1 l1 l2 .
Proof.
  induction l1; intros.
  - inversion H. destruct hd; inversion H0.
  - inversion H; subst. destruct hd; inversion H0; subst; simpl in *.
    + constructor. auto.
    + constructor; auto. apply IHl1. constructor; auto.
Qed.

Lemma wf_order_from_order1 : well_founded order.
Proof.
  red. intros. induction a using (well_founded_induction wf_order1).
  constructor. intros. apply H. apply order_order1. auto.
Qed.

End X.
