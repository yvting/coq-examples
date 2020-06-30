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

(** ** Debug *)

Set Typeclasses Debug.

Definition foo x := if eqb x x then "Of course" else "Impossible".

Fail Check (foo true).

Class Show (A:Type) :=
{
  show: A -> string;
}.

Fixpoint string_of_nat_aux (time n : nat) (acc : string) : string :=
  let d := match n mod 10 with
           | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5"
           | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"
           end in
  let acc' := d ++ acc in
  match time with
    | 0 => acc'
    | S time' =>
      match n / 10 with
        | 0 => acc'
        | n' => string_of_nat_aux time' n' acc'
      end
  end.
Definition string_of_nat (n : nat) : string :=
  string_of_nat_aux n n "".
Instance showNat : Show nat :=
  {
    show := string_of_nat
  }.

Inductive baz := Baz : nat -> baz.
Instance baz1 : Show baz :=
  {
    show b :=
      match b with
        Baz n => "Baz: " ++ show n
      end
  }.
Instance baz2 : Show baz :=
  {
    show b :=
      match b with
        Baz n => "[" ++ show n ++ " is a Baz]"
      end
  }.

Existing Instance baz1.

Compute (show (Baz 42)).

Remove Hints baz1 baz2: typeclass_instances.

Instance baz3 : Show baz | 2 :=
  {
    show b :=
      match b with
        Baz n => "Use me first! " ++ show n
      end
  }.
Instance baz4 : Show baz | 3 :=
  {
    show b :=
      match b with
        Baz n => "Use me second! " ++ show n
      end
  }.
Compute (show (Baz 42)).
