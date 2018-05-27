Require Import Coq.Relations.Relation_Definitions.
Require Import Coq.Arith.Arith String.

Class Reflexive (A:Type) (R: relation A) :=
{
  reflexivity: forall x, R x x;
}.

Class Transitive (A:Type) (R: relation A) :=
{
  transitivity: forall x y z, R x y -> R y z -> R x z;
}.

Generalizable Variables x y z w A R.

Lemma trans3 : forall `{Transitive A R}, 
    `{R x y -> R y z -> R z w -> R x w}.
Proof.
  intros A R H x y z w H0 H1 H2.
  apply transitivity with y; auto.
  apply transitivity with z; auto.
Defined.

Class PreOrder (A : Type) (R : relation A) :=
  { PreOrder_Reflexive :> Reflexive A R ;
    PreOrder_Transitive :> Transitive A R }.

Lemma trans3_pre : forall `{PreOrder A R}, 
    `{R x y -> R y z -> R z w -> R x w}.
Proof. intros. eapply trans3; eassumption. Defined.

From mathcomp.ssreflect Require Import ssreflect ssrbool.
Require Import Setoid.

Print decidable.

Class Dec P :=
{
  dec: decidable P
}.

Class Eq A :=
  {
    eqb : A -> A -> bool
  }.

Class EqDec (A: Type) {H: Eq A} :=
  {
    eqb_eq : forall x y, eqb x y = true <-> x = y
  }.

Instance natEq : Eq nat :=
  {
    eqb := Nat.eqb
  }.
  
Instance natEqDec : EqDec nat :=
  {
    eqb_eq := Nat.eqb_eq
  }.


Instance EqDec_DEC {A} `{H: EqDec A} (x y:A) : Dec (x = y).
Proof.
  constructor. red. 
  destruct (eqb x y) eqn:EQ.
  - left. rewrite <- eqb_eq. auto.
  - right. intros NEQ. rewrite <- eqb_eq in NEQ. congruence.
Qed.

Instance Dec_conj {P Q} `{Dec P} `{Dec Q} : Dec (P /\ Q).
Proof.
  constructor.
  red. destruct H. destruct H0. red in dec0. red in dec1.
  destruct dec0; destruct dec1.
  - left. auto.
  - right. intros PQ. destruct PQ. auto.
  - right. intros PQ. destruct PQ. auto.
  - right. intros PQ. destruct PQ. auto.
Qed.

Instance Dec_neg {P} `{Dec P} : Dec (~P).
Proof.
  constructor.
  destruct H. red in dec0. red. destruct dec0.
  - right. intros nP. auto.
  - left. auto.
Qed.

Instance Dec_disj {P Q} `{Dec P} `{Dec Q} : Dec (P \/ Q).
Proof.
  constructor.
  destruct H, H0. destruct dec0, dec1; red. 
  - left. auto.
  - left. auto.
  - left. auto.
  - right. intros PorQ. destruct PorQ; auto.
Qed.

Require Import Lists.List.


Fixpoint All {T : Type} (P : T -> Prop) (l : list T) : Prop :=
  match l with
  | nil => True
  | x :: l' => P x /\ All P l'
  end.

Instance Dec_all {T:Type} (P:T -> Prop) (l:list T) `{forall a, Dec (P a)} : Dec (All P l).
Proof.
  constructor. red. induction l; intros.
  - simpl. left. auto.
  - simpl. specialize (H a). destruct H. red in dec0. destruct dec0.
    + destruct IHl. 
      left. auto. 
      right. intros H. destruct H as [H1 H2]. auto.
    + destruct IHl.
      right. intros H. destruct H as [H1 H2]. auto.
      right. intros H. destruct H as [H1 H2]. auto.
Qed.

Notation "P '?'" :=
  (match (@dec P _) with
   | left _ => true
   | right _ => false
   end)
  (at level 100).


Open Scope string_scope.

Definition silly_fun1 (x y z : nat) :=
  if andb (beq_nat x y) (andb (beq_nat y z) (beq_nat x z))
  then "all equal"
  else "not all equal".

Definition silly_fun2 (x y z : nat) :=
  if (x = y /\ y = z /\ x = z)? 
  then "all equal"
  else "not all equal".
    