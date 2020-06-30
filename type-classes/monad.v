Require Import List.

Import ListNotations.

Class Monad (M: Type -> Type) :=
  {
    ret: forall {T}, T -> M T;
    bind: forall {T U}, M T -> (T -> M U) -> M U;
  }.

Instance optionMonad : Monad option :=
  {
    ret T x := Some x;
    bind T U v c :=
      match v with
      | None => None
      | Some x => c x
      end;
  }.

Notation " X <- M1 ;; M2 " :=
  (bind M1 (fun X => M2)) (at level 100, M1 at next level, right associativity).

Fixpoint nth_opt {A : Type} (n : nat) (l : list A) : option A :=
  match l with
  | [] => None
  | h :: t => if Nat.eqb n 0 then Some h else nth_opt (n-1) t
  end.

Set Typeclasses Debug.

Definition sum3 (l: list nat) : option nat :=
  x1 <- (nth_opt 0 l) ;;
  x2 <- (nth_opt 1 l) ;;
  x3 <- (nth_opt 2 l) ;;
  ret (x1 + x2 + x3).

Compute (sum3 [1;2;3]).
Compute (sum3 [1;2]).


Definition liftM 
           {M:Type -> Type} {H: Monad M}
           {A B} (f: A -> B) 
  : M A -> M B :=
  fun x => x1 <- x ;; ret (f x1).
    
Definition liftM2
           {M:Type -> Type} {H: Monad M}
           {A B C} (f: A -> B -> C)
  : M A -> M B -> M C :=
  fun x y => x1 <- x ;; liftM (f x1) y.

Definition liftM3
           {M:Type -> Type} {H: Monad M}
           {A B C D} (f: A -> B -> C -> D)
  : M A -> M B -> M C -> M D :=
  fun x y z => x1 <- x ;; liftM2 (f x1) y z.

Definition sum3opt' (n1 n2: option nat) :=
  liftM2 plus n1 n2.

Compute (sum3opt' (Some 1) (Some 2)).
Compute (sum3opt' None (Some 2)).
