Require Import String.
Require Import Arith.
Open Scope string_scope.

Class Show A : Type := 
  {
    show : A -> string
  }.

Instance showBool : Show bool:=
  {
    show := fun b => if (b:bool) then "true" else "false"
  }.

Compute (show true).

Inductive Color : Type := Red | Blue | Green.

Instance showColor : Show Color :=
  {
    show :=
      fun c =>
        match c with
        | Red => "red"
        | Blue => "blue"
        | Green => "green"
        end
  }.

Compute (show Red).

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

Compute (show 300).

Instance ShowNatBoolPair : Show (nat * bool) :=
  {
    show := fun '(n,b) => "(" ++ show n ++ ", " ++ show b ++ ")"
  }.

Compute (show (42, false)).

Definition showOneNat(a:nat) : string :=
  "The value is " ++ show a.

Definition showOne {A:Type} `{Show A} (a:A) : string :=
  "The value is " ++ show a.

Compute (showOne 42).
Compute (showOne true).

Definition showTwo {A B:Type} `{Show A} `{Show B}
           (a: A) (b: B) : string :=
  "First is " ++ show a ++ " and second is " ++ show b.

Compute (showTwo 42 true).

Class Eq A : Type :=
  {
    eqb: A -> A -> bool
  }.

Instance eqBool : Eq bool :=
  {
    eqb a b := 
      match a, b with
      | true, true => true
      | true, false => false
      | false, true => false
      | false, false => true
      end
  }.

Compute (eqb true false).

Instance eqNat : Eq nat :=
  {
    eqb := beq_nat
  }.

Compute (eqb 1 2).

Instance eqB2B : Eq (bool -> bool) :=
  {
    eqb f1 f2 :=
      andb (eqb (f1 true) (f2 true))
           (eqb (f1 false) (f2 false))
  }.

Compute (eqb (fun b => (negb (negb b))) (fun b => b)).