From Coq Require Import Program.

Inductive udu : Set -> Set :=
| Unit: udu unit
| Double_unit: udu (unit *unit).

Program Definition unit_twelve (x: udu unit) : nat :=
  match x in udu T return T = unit -> nat with
  | Unit => fun e => 12
  | Double_unit => fun e => _
  end eq_refl.
Next Obligation.
  (** Not provable because it may need extra axioms,
      See the paper for discussion **)
Abort.
