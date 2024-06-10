From Coq Require Import RelationClasses List.

Section X.

Context {T : Type} {rel: T -> T -> Prop} {WF: well_founded rel}.

Definition G := list T.

Inductive order : G -> G -> Prop :=
| rel1: forall h1 h2 t,
    rel h1 h2 -> order (h1::t) (h2::t)
| rel2: forall h t1 t2,
    order t1 t2 -> order (h::t1) (h::t2)
.

Goal well_founded order.
  red. induction a; constructor; intros. inversion H.
  revert a0 IHa y H. induction a using (well_founded_induction WF). intros.
  inversion H0; subst. pose proof H _ H3 _ IHa. constructor. auto.
  clear H0. revert t1 H3. induction IHa. intros. 
  constructor. intros.
  inversion H2; subst.
  pose proof H _ H6 _ (H0 _ H3). constructor. auto.
  eapply H1; eauto.
Qed.
