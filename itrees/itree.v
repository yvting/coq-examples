Require Import Arith.Arith.

Definition void := Empty_set.

(** ITree *)

CoInductive itree (E:Type -> Type) (R:Type): Type :=
| Ret (r:R)
| Tau (t: itree E R)
| Vis {A:Type} (e: E A) (k: A -> itree E R).

Arguments Ret {E} {R} _.
Arguments Tau {E} {R} _.
Arguments Vis {E} {R} {A} _ _.


(** Example: ITree with I/O Events *)

Inductive IO: Type -> Type :=
| Input: IO nat
| Output: nat -> IO unit.

CoFixpoint echo: itree IO void :=
  Vis Input (fun x => Vis (Output x) (fun _ => echo)).

CoFixpoint spin: itree IO void :=
  Tau spin.

CoFixpoint kill9: itree IO unit :=
  Vis Input (fun x => if x =? 9 then Ret tt else kill9).


(** ITree as monads *)

(**
(* Error: unguarded recursive call *)
CoFixpoint bind {E R S} (t: itree E R) (k: R -> itree E S) : itree E S :=
  match t with
  | Ret r => (k r)
  | Tau t => Tau (bind t k)
  | Vis e k' => Vis e (fun x => bind (k' x) k)
  end.
*)

Definition bind {E R S} (t: itree E R) (k: R -> itree E S) : itree E S :=
  (cofix bind_ u :=
     match u with
     | Ret r => (k r)
     | Tau t => Tau (bind_ t)
     | Vis e k' => Vis e (fun x => bind_ (k' x))
     end) t.

Definition ret {E R} (x:R) := @Ret E R x.

Notation "x <- t1 ;; t2" := (bind t1 (fun x => t2)) (at level 100, t1 at next level, right associativity).
Notation "t1 ;; t2" := (bind t1 (fun _ => t2)) (at level 100, right associativity).

Definition trigger {E: Type -> Type} {A: Type} (e: E A): itree E A :=
  Vis e (fun x => ret x).

CoFixpoint echo2: itree IO void :=
  x <- (trigger Input) ;; trigger (Output x) ;; (Tau echo2).


(** Equivalence up to Tau modulo r *)

Section EUTT.

Context {E:Type -> Type} {A B: Type} (r: A -> B -> Prop).

Inductive euttF (sim: itree E A -> itree E B -> Prop) 
  : itree E A -> itree E B -> Prop :=
| EqRet a b: r a b -> euttF sim (ret a) (ret b)
| EqVis {R} (e: E R) k1 k2: (forall v, sim (k1 v) (k2 v)) -> euttF sim (Vis e k1) (Vis e k2)
| EqTau t1 t2: sim t1 t2 -> euttF sim (Tau t1) (Tau t2)
| EqTauL t1 t2: euttF sim t1 t2 -> euttF sim (Tau t1) t2
| EqTauR t1 t2: euttF sim t1 t2 -> euttF sim t1 (Tau t2).

End EUTT.
