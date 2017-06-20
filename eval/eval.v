Inductive tm : Type := .

Inductive step : tm -> tm -> Prop :=
.

Inductive nstep : nat -> tm -> tm -> Prop :=
| nstepO : forall a, nstep 0 a a
| nstepS : forall n a b c, step a b -> nstep n b c -> nstep (S n) a c.


Definition can_reduce (a:tm) : Prop := 
  exists b, step a b.

Axiom can_reduce_dec : forall a, 
    {can_reduce a} + {~can_reduce a}.

Lemma can_reduce_negneg : forall a,
  ~~can_reduce a -> can_reduce a.
Proof.
  intros a H.
  destruct (can_reduce_dec a) as [H1|H1].
  - assumption.
  - exfalso. auto.
Qed.

Definition eval (a b: tm) : Prop := 
  (exists n, nstep n a b) /\ ~(can_reduce b).

Definition converge (a:tm) : Prop := 
  exists b, eval a b.

Definition diverge (a:tm) : Prop :=
  forall b n, nstep n a b -> can_reduce b.


Lemma diverge_to_not_converge : forall a,
  diverge a -> ~(converge a).
Proof.
  intros a Hdv. red. intros Hcv.
  unfold diverge in Hdv. unfold converge in Hcv.
  destruct Hcv as [b Hcv]. unfold eval in Hcv.
  destruct Hcv as [Hnstep Hred]. 
  destruct Hnstep as [n Hnstep].
  apply Hred. apply Hdv with (n:=n). assumption.
Qed.

Lemma not_converge_to_notnotstep : forall a b n,
  ~(converge a) -> nstep n a b -> ~~(can_reduce b).
Proof.
  intros a b n Hncv Hnstep. red. intros Hnred.
  unfold converge in Hncv. 
  assert (eval a b). unfold eval. split; eauto.
  apply Hncv. eauto.
Qed.

Lemma not_converge_to_diverge : forall a,
  ~(converge a) -> diverge a.
Proof.
  intros a Hcv. unfold diverge.
  intros b n Hnstep.
  apply can_reduce_negneg. 
  apply not_converge_to_notnotstep with (a:=a) (n:=n); assumption.
Qed.

