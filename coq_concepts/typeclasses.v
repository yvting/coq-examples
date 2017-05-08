(* Use inductive types to mimic type classes *)

Module S.

Inductive Eq (A:Type) :=
| mkEq : (A -> A -> bool) -> Eq A.

Definition eq (A:Type) (e: Eq A) : A -> A -> bool :=
  match e with
    | mkEq _ f => f
  end.

End S.

Class Eq (A:Type).
  