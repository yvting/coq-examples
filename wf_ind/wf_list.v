From Coq Require Import Lists.List.

Set Implicit Arguments.

Import ListNotations.
Open Scope list_scope.

(* Well-founded induction on lists of well-founded terms *)
Section WfList.

  Parameter A: Type.
  Parameter R: A -> A -> Prop.

  Hypothesis wf_R: well_founded R.

  (* Accessiblity relation for lists *)
  Inductive RL : list A -> list A -> Prop :=
  | RL_head: forall a b l, 
      R a b -> RL (a :: l) (b :: l)
  | RL_cons: forall a l l',
      RL l l' -> RL (a :: l) (a :: l').

  Lemma wf_RL_aux: forall l, Acc RL l.
  Proof.
    induction l as [|a l'].
    - constructor. inversion 1.
    - revert l' IHl'.
      apply well_founded_induction 
        with (P := fun a => forall l', Acc RL l' -> Acc RL (a :: l')) (R:= R); auto.
      intros. constructor.
      inversion 1; subst.
      + auto.
      + clear H1. revert l H4.
        induction H0.
        intros. constructor.
        inversion 1; subst.
        ++ auto.
        ++ eapply H1; eauto.
  Qed.

  Lemma wf_RL: well_founded RL.
  Proof.
    unfold well_founded.
    apply wf_RL_aux.
  Qed.
  
  (* Accessiblity relation for lists *)
  Inductive RL' : list A -> list A -> Prop :=
  | RL'_intro: forall a b l1 l2,
      R a b ->
      RL' (l1 ++ (a :: l2)) (l1 ++ (b :: l2)).

  Lemma RL'_cons: forall l1 l2 a,
      RL' l1 l2 -> RL' (a::l1) (a::l2).
  Proof.
    induction 1.
    repeat rewrite app_comm_cons.
    constructor; auto.
  Qed.

  Lemma RL_app: forall l1 l2 a b,
      R a b -> RL (l1 ++ a::l2) (l1 ++ b::l2).
  Proof.
    induction l1 as [|h1 l1].
    - cbn. intros. constructor. auto.
    - cbn. intros.
      constructor. auto.
  Qed.

  Lemma RL_RL'_equiv: forall l1 l2, 
      RL l1 l2 <-> RL' l1 l2.
  Proof.
    split.
    - induction 1.
      apply RL'_intro with (l1 := nil); auto.
      apply RL'_cons; auto.
    - induction 1.
      apply RL_app; auto.
  Qed.

  Lemma wf_RL': well_founded RL'.
  Proof.
    unfold well_founded.
    apply (well_founded_induction wf_RL)
      with (P := fun a => Acc RL' a).
    intros.
    constructor. intros.
    rewrite <- RL_RL'_equiv in H0.
    auto.
  Qed.

End WfList.
