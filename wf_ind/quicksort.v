Require Import Lists.List Omega.
Require Import Coq.Arith.Arith.

Set Implicit Arguments.

Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.


(** ** Auxiliary lemmas *)
Lemma filter_length: forall (A:Type) (l:list A) f,
    length (filter f l) <= length l.
Proof.
  induction l as [| h l']; cbn.
  - intros. omega.
  - intros. destruct (f h) eqn:FH; cbn.
    + generalize (IHl' f). intros. omega.
    + generalize (IHl' f). intros. omega.
Qed.


(** ** Equivalence between qsAcc and acc qsR *)
Inductive qsAcc : list nat -> Type :=
| qsAcc_nil: qsAcc nil
| qsAcc_cons: forall x xs, qsAcc (filter (fun y => y <? x) xs) ->
                      qsAcc (filter (fun y => x <=? y) xs) ->
                      qsAcc (x:: xs).

Inductive qsR : list nat -> list nat -> Prop :=
| qsR_cons1: forall x xs, qsR (filter (fun y => y <? x) xs) (x::xs)
| qsR_cons2: forall x xs, qsR (filter (fun y => x <=? y) xs) (x::xs).

Lemma qsAcc_imply1: forall l, qsAcc l -> Acc qsR l.
Proof.
  induction 1.
  - constructor.
    intros y QSR.
    inversion QSR.
  - constructor.
    inversion 1; subst; assumption.
Qed.
    
Lemma qsAcc_imply2: forall l, Acc qsR l -> qsAcc l.
Proof.
  induction 1.
  destruct x as [| h x'].
  - constructor.
  - constructor; apply H0; constructor.
Qed.

(* Lemma qsAcc_equiv: forall l, Acc qsR l <-> qsAcc l. *)
(* Proof. *)
(*   intros. constructor. *)
(*   - apply qsAcc_imply2. *)
(*   - apply qsAcc_imply1. *)
(* Qed. *)


(** ** Totality of qsAcc and Acc qsR *)
Lemma qsAcc_total_aux: forall n l, length l < n -> qsAcc l.
Proof.
  induction n as [| n'].
  - intros. omega.
  - intros l LE.
    destruct l as [| h l']; cbn in *.
    + constructor.
    + constructor.
      * apply IHn'. 
        eapply le_lt_trans.
        apply filter_length. omega.
      * apply IHn'.
        eapply le_lt_trans.
        apply filter_length. omega.
Qed.

Lemma qsAcc_total: forall l, qsAcc l.
Proof.
  intros. eapply qsAcc_total_aux.
  instantiate (1:= (1 + length l)).
  omega.
Qed.

Lemma qsR_well_founded: well_founded qsR.
Proof.
  red. intros.
  apply qsAcc_imply1.
  apply qsAcc_total.
Qed.


(** ** Definition of quick sort *)

(** Quicksort via explicit definition of accessors *)

Fixpoint quick_sort_qsAcc l (w:qsAcc l) {struct w} : list nat :=
  match w with
  | qsAcc_nil => []
  | qsAcc_cons x xs w1 w2 =>
    (quick_sort_qsAcc w1) ++ (x :: (quick_sort_qsAcc w2))
  end.

Definition quick_sort l : list nat :=
  quick_sort_qsAcc (qsAcc_total l).

Eval compute in (quick_sort [2; 1; 7; 4; 2; 3]).

(** Quicksort via well-foundedness *)

Definition quick_sort_acc l (r: forall l', qsR l' l -> list nat) : list nat :=
  match l as m return m = l -> list nat with
  | nil => fun EQ => nil
  | x :: xs => 
    fun EQ =>
      (let l1 := r (filter (fun y => y <? x) xs) 
                   (eq_ind (x::xs) 
                           (fun l => qsR (filter (fun y => y <? x) xs) l)
                           (qsR_cons1 x xs) l EQ) in
       let l2 := r (filter (fun y => x <=? y) xs) 
                   (eq_ind (x::xs)
                           (fun l => qsR (filter (fun y => x <=? y) xs) l)
                           (qsR_cons2 x xs) l EQ) in
       l1 ++ x :: l2)
  end (eq_refl l).

Definition quick_sort_wf :=
  Fix qsR_well_founded (fun _ => list nat) quick_sort_acc.
  
Eval compute in (quick_sort_wf [2; 1; 7; 4; 2; 3]).
