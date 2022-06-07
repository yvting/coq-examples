From Coq Require Import Logic.Classical_Prop.

(** * not_exitst iff forall_not *)
Lemma not_exists_forall_not: forall (T: Type) (P: T -> Prop),
  ~(exists x, P x) -> forall x, ~(P x).
Proof.
  intros T P NE x.
  intros PH.
  apply NE.
  eauto.
Qed.
  
Lemma forall_not_not_exists: forall (T: Type) (P: T -> Prop),
  (forall x, ~(P x)) -> ~(exists x, P x).
Proof.
  intros T P FP.
  intros EP.
  inversion EP.
  generalize (FP x). intros NP.
  eauto.
Qed.

Theorem not_exitst_iff_forall_not : forall (T: Type) (P: T -> Prop),
  ~(exists x, P x) <-> forall x, ~(P x).
Proof.
  intros. split.
  apply not_exists_forall_not.
  apply forall_not_not_exists.
Qed.

(** * not_forall ?? exists_not *)

(** Requires Classical Logic *)
Lemma not_forall_exists_not: forall (T: Type) (P: T -> Prop),
  ~(forall x, P x) -> exists x, ~(P x).
Proof.
  intros T P NF.
  apply NNPP.
  intros NEN.
  apply NF.
  intros.
  apply NNPP.
  intros NP.
  apply NEN.
  eauto.
Qed.

Lemma exists_not_not_forall: forall (T: Type) (P: T -> Prop),
  (exists x, ~(P x)) -> ~(forall x, P x).
Proof.
  intros T P EP FP.
  inversion EP.
  eauto.
Qed.
