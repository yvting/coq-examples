(* Use inductive types to mimic type classes *)

Module S.

Inductive Eq (A:Type) :=
| mkEq : (A -> A -> bool) -> Eq A.

Definition eq (A:Type) (e: Eq A) : A -> A -> bool :=
  match e with
    | mkEq _ f => f
  end.

End S.

(* Example from the coq website at 
  https://coq.inria.fr/refman/Reference-Manual023.html *)
Class EqDec (A:Type) := {
  eqb : A -> A -> bool ;
  eqb_leibniz : forall x y, eqb x y = true -> x = y
}.

Instance unit_EqDec : EqDec unit := {
  eqb x y := true ;
  eqb_leibniz x y H :=
    match x, y return x = y with tt, tt => eq_refl tt end
}.

(* Example from stackoverflow at
  http://stackoverflow.com/questions/29872260/coq-typeclasses-vs-dependent-records *)
Class monoid (A:Type) := {
  op : A -> A -> A;
  id : A;
  opA : forall x y z, op x (op y z) = op (op x y) z;
  idL : forall x, op id x = x;
  idR : forall x, op x id = x
}.

Require Import Arith.

Instance nat_plus_monoid : monoid nat := {
  op := plus;
  id := 0;
  opA := plus_assoc;
  idL := plus_O_n;
}.
Proof.
  induction x as [|x'].
  - reflexivity.
  - simpl. rewrite IHx'. reflexivity.
Qed.

Definition times_3 (n:nat) := op n (op n n).

(* Example from the paper by Sozeau and Oury *)

Class eq (A:Type) := {
  eqbl : A -> A -> bool
}.

Fixpoint beq_nat (n m : nat) : bool :=
  match n with
  | O => match m with
         | O => true
         | S m' => false
         end
  | S n' => match m with
            | O => false
            | S m' => beq_nat n' m'
            end
  end.

Instance eq_nat : eq nat := {
  eqbl := beq_nat
}.

Definition relation (A:Type) := A -> A -> Prop.

Class Reflexive (A:Type) (R: relation A) := {
  reflexive : forall x : A, R x x
}.

Instance Reflv (A:Type) : Reflexive A (fun x y => x=y) := {
  reflexive x := refl_equal x
}.

Definition v (A:Type) (x:A) : (x = x) := reflexive x.