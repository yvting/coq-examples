Require Import ZArith.

Class C (A:Type) :=
{
  g: A -> option A
}.

Instance C_int : C nat :=
{
  g x := Some x
}.

Instance C_Z : C Z :=
{
  g x := None
}.


Definition f {A:Type} `{C A} (x:A) :=
  g x.

Compute (f 1). (* Some 1 *)

Compute (f 2%Z). (* None *)
