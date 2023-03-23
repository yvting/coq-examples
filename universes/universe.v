Check 0.

Check nat.

Check Set.

Check Type.

Set Printing Universes.

Check nat.

Check Set.

Check Type.


(* Predicativity *)
Inductive fin : nat -> Set :=
| First : forall n, fin (S n)
| Next : forall n, fin n -> fin (S n).

Check forall T:nat, fin T.

Check forall T:Set, T.

Check forall T:Type, T.

Definition id (T: Set)  (x: T) : T := x.
Check id _ 0.
Fail Check id Set.

Reset id.
Definition id {T: Type} (x: T) : T := x.
Print id.

Check id 0.
Check id Set.
Check id Type.
Check id id.


Inductive exp : Type -> Type :=
| Const : forall {T: Type}, T -> exp T
| Pair  : forall {T1 T2}, exp T1 -> exp T2 -> exp (T1 * T2)
| Eq    : forall {T}, exp T -> exp T -> exp bool.

Check Const 0.

Check Pair (Const 0) (Const tt).

Check Eq (Const nat) (Const bool).

Print exp.
Check exp Type.
Fail Check Const (Const 0).

Print Universes.

Print prod.

Check (nat, (Type, Set)).

Inductive prod' : Type -> Type -> Type :=
| pair' : forall {A B}, A -> B -> prod' A B.

Print prod'.

Fail Check (pair' nat (pair' Type Set)).

Print sig.
Print ex.

Definition projS A (P : A -> Prop) (x: sig P) : A :=
  match x with
  | exist _ v _ => v
  end.

Fail Definition projS' A (P : A -> Prop) (x: ex P) : A :=
  match x with
  | ex_intro _ v _ => v
  end.

Definition sym_sig (x: sig (fun n => n = 0)) : sig (fun n => 0 = n) :=
  match x with
  | exist _ v P => exist _ v (sym_eq P)
  end.

Definition sym_ex (x: ex (fun n => n = 0)) : ex (fun n => 0 = n) :=
  match x with
  | ex_intro _ v P => ex_intro _ v (sym_eq P)
  end.

Check forall P Q : Prop, P \/ Q -> Q \/ P.

Check (forall (T:Type), T -> T).

Inductive expP : Type -> Prop :=
| ConstP : forall T, T -> expP T
| PairP : forall T1 T2, expP T1 -> expP T2 -> expP (T1 * T2)
| EqP : forall T, expP T -> expP T -> expP bool.

Check (forall T1 T2:Type, expP T1 -> expP T2 -> expP (T1 * T2)).
Check (Type -> Prop).

Check (ConstP _ (ConstP _ 0)).
