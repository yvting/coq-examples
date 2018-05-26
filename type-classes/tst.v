Require Import String.
Require Import Arith.
Require Import Lists.List.

Open Scope string_scope.

Module PlayGround.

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

Instance showPair {A B: Type} `{Show A} `{Show B} : Show (A * B) :=
  {
    show := fun '(a,b) => "(" ++ show a ++ "," ++ show b ++ ")"
  }.

Compute (show (Red,false)).

Instance eqPair {A B: Type} `{Eq A} `{Eq B} : Eq (A * B) :=
  {
    eqb :=
      fun '(a1,b1) => fun '(a2,b2) =>
                     andb (eqb a1 a2) (eqb b1 b2)
  }.

Compute (eqb (true, 3) (false, 3)).

Fixpoint showListAux {A:Type} (l:list A) (f: A -> string) : string :=
  match l with
  | nil => ""
  | a::nil => f a
  | a::l' => 
    (f a) ++ "," ++ showListAux l' f
  end.

Instance showList {A:Type} `{Show A} : Show (list A) :=
  {
    show l := "[" ++ (showListAux  l show) ++ "]"
  }.

Compute (show (1::2::nil)).

Fixpoint eqListAux {A:Type} (f: A -> A -> bool) (l1 l2: list A) := 
  match l1, l2 with 
  | nil, nil => true
  | (a1::l1'), (a2::l2') =>
    andb (f a1 a2) (eqListAux f l1' l2')
  | _, _ => false
  end.

Instance eqList {A:Type} `{Eq A} : Eq (list A) :=
  {
    eqb l1 l2 := eqListAux eqb l1 l2
  }.

Compute (eqb (1::nil) (1::2::nil)).

Instance showOption {A:Type} `{Show A} : Show (option A) :=
  {
    show v :=
      match v with
      | None => "None"
      | Some v' => "Some(" ++ show v' ++ ")"
      end
  }.

Compute (show (Some 1)).

Instance eqOption {A:Type} `{Eq A} : Eq (option A) :=
  {
    eqb v1 v2 :=
      match v1, v2 with
      | None, None => true
      | Some v1', Some v2' => eqb v1' v2'
      | _, _ => false
      end
  }.

Compute (eqb (Some 1) (Some 1)).
Compute (eqb (Some 1) (Some 2)).

Instance eqB2Any {A:Type} `{Eq A} : Eq (bool -> A) :=
  {
    eqb f1 f2 :=
      andb (eqb (f1 true) (f2 true))
           (eqb (f1 false) (f2 false))
  }.

Compute (eqb (fun (b1 b2:bool) => 
                if b1 then 
                  (if b2 then 1 else 0)
                else
                  0)
             (fun (b1 b2:bool) =>
                if b2 then
                  (if b1 then 1 else 0)
                else 
                  0)).

Class Ord A `{Eq A} : Type :=
  {
    le: A -> A -> bool
  }.

Instance natOrd : Ord nat :=
  {
    le := Nat.leb
  }.

Definition max {A:Type} `{Ord A} (x y:A) : A :=
  if le x y then y else x.

Instance pairOrd {A B:Type} `{Ord A} `{Ord B} : Ord (A * B) :=
  {
    le x y := 
      match x, y with
      | (a1,b1), (a2, b2) =>
        andb (le a1 a2) (le b1 b2)
      end
  }.

Instance optionOrd {A:Type} `{Ord A} : Ord (option A) :=
  {
    le a b := 
      match a with
      | None => true
      | Some a' =>
        match b with
        | None => false
        | Some b' => le a' b'
        end
      end
      (* match a, b with *)
      (* | None, _ => true *)
      (* | Some a', None => false *)
      (* | Some a', Some b' => le a b *)
      (* end *)
  }.

Fixpoint listOrdAux {A:Type} (le: A -> A -> bool) (l1 l2: list A) : bool :=
  match l1, l2 with
  | nil, _ => true
  | (x1::l1'), nil => false
  | (x1::l1'),(x2::l2') =>
    andb (le x1 x2) (listOrdAux le l1' l2')
  end.

Instance listOrd {A:Type} `{Ord A} : Ord (list A) :=
  {
    le l1 l2 := listOrdAux le l1 l2
  }.

Definition max1 {A:Type} `{Ord A} (x y: A) :=
  if le x y then y else x.

Generalizable Variable A.

Definition showOne1 `{Show A} (a : A) : string :=
  "The value is " ++ show a.

Generalizable Variable  x y.

Lemma commutative_property : `{x + y = y + x}.
Proof. intros. rewrite Nat.add_comm. auto. Qed.

Check commutative_property.

Definition implicit_fun := `{x + y}.

Compute (@implicit_fun 2 3).

Definition implicit_fun1 := `(x + y).

Compute (implicit_fun1 2 5).


(** Exmaples of records **)
Record Point :=
  Build_point
    {
      px: nat;
      py: nat;
    }.

Check (Build_point 2 3).

Check {| px := 2; py := 3 |}.

Definition r: Point := {| px := 3; py := 4 |}.

Compute (r.(px) + r.(py)).

Record LabeledPoint (A:Type) : Type :=
  Build_labelpoint {
      lpx : nat;
      lpy : nat;
      label : A
    }.

Check {| lpx := 3; lpy := 3; label := "hello" |}.

Set Printing All.

Print Show.
Print showNat.
Print show.

Unset Printing All.

Definition eg42 := show 42.

Set Printing Implicit.

Print eg42.

Unset Printing Implicit.

Print HintDb typeclass_instances.

Set Typeclasses Debug.
Check (show 42).

Check (show (true, 42)).

Unset Typeclasses Debug.

Class EqDec (A: Type) {H: Eq A} :=
  {
    eqb_eq : forall x y, eqb x y = true <-> x = y
  }.

Instance eqdecNat : EqDec nat :=
  {
    eqb_eq := Nat.eqb_eq
  }.

Instance eqdecBool' : EqDec bool :=
  {
  }.
Proof.
  intros; destruct x; destruct y; simpl; unfold iff; auto.
Qed.

Instance eqdecBool'' : EqDec bool.
Proof.
  constructor.
  intros; destruct x; destruct y; simpl; unfold iff; auto.
Qed.

Lemma eqb_fact `{EqDec A} : forall (x y z : A),
  eqb x y = true -> eqb y z = true -> x = z.
Proof.
  intros.
  rewrite eqb_eq in H1.
  rewrite eqb_eq in H2.
  congruence.
Qed.