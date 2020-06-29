Require Import Arith.
Require Import List.
Require Import Ascii String.

Open Scope string_scope.

Import ListNotations.

Class Eq (A:Type) :=
  {
    eqb : A -> A -> bool;
  }.

Instance eqNat : Eq nat :=
  {
    eqb := Nat.eqb;
  }.

Class EqDec (A:Type) {H: Eq A}:=
  {
    eqb_eq: forall x y, eqb x y = true <-> x = y
  }.

Instance eqdecNat: EqDec nat :=
  {
    eqb_eq := Nat.eqb_eq;
  }.


Definition decidable (P:Prop) := {P} + {~P}.

Class Dec (P:Prop) := 
  {
    dec: decidable P;
  }.

Instance EqDec__Dec {A} `{H: EqDec A} (x y: A) : Dec(x = y).
Proof.
  constructor. red.
  destruct (eqb x y) eqn:E.
  - rewrite eqb_eq in E. auto.
  - right. intros EQ. rewrite <- eqb_eq in EQ. congruence.
Defined.

Instance conj__Dec {P Q} {H: Dec P} {I: Dec Q} : Dec (P /\ Q).
Proof.
  constructor. red.
  destruct H as [D]; destruct D; destruct I as [D]; destruct D; intuition.
Defined.

Instance neg__Dec {P} {H: Dec P} : Dec(~P).
Proof.
  constructor. red.
  destruct H as [D]. destruct D; intuition.
Qed.

Instance disj__Dec {P Q} {H: Dec P} {I: Dec Q} : Dec (P \/ Q).
Proof.
  constructor. red.
  destruct H as [D]; destruct D; destruct I as [D]; destruct D; intuition.
Qed.

Fixpoint All {T : Type} (P : T -> Prop) (l : list T) : Prop :=
  match l with
  | [] => True
  | x :: l' => P x /\ All P l'
  end.

Instance allDec {T:Type} (P:T -> Prop) {H: forall a, Dec (P a)} (l: list T)  
  : Dec (All P l).
Proof.
  constructor. red.
  induction l as [| e l].
  - cbn. auto.
  - destruct (H e) as [D].
    destruct D; destruct IHl; cbn; tauto.
Qed.

Notation "P '?'" :=
  (match (@dec P _) with
   | left _ => true
   | right _ => false
   end)
  (at level 100).

Definition silly_fun2 (x y z : nat) :=
  if (x = y /\ y = z /\ x = z)?
  then "all equal"
  else "not all equal".

Compute (silly_fun2 1 1 1).
Compute (silly_fun2 1 1 2).
