(** * Cantor's Theorem *)
From Coq Require Import Setoid.

Definition subjective {X Y:Type} (f: X -> Y) :=
  forall y:Y, exists x, f x = y.

Theorem cantor X: 
  ~ exists f: X -> X -> Prop, subjective f.
Proof.
  intros H.
  destruct H as (f & SJ).
  red in SJ.
  generalize (SJ (fun x => ~ f x x)).
  intros (x & EQ).
  assert (f x x = ~ f x x) as NEQ.
  { 
    pattern (f x) at 1.
    rewrite EQ.
    reflexivity.
  }
  assert (f x x -> ~f x x) as FX1.
  { 
    rewrite <- NEQ. 
    auto.
  }
  assert (~f x x) as FX2.
  {
    intros H. 
    apply FX1; auto.
  }
  apply FX2.
  rewrite NEQ.
  assumption.
Qed.
    
  
Theorem cantor' X:
  ~ exists f: X -> X -> Prop, subjective f.
Proof.
  intros H.
  destruct H as (f & SJ).
  pose (g := fun x => not (f x x)).
  destruct (SJ g) as (x & EQ).
  assert (EQ1: g x <-> f x x).
  { 
    rewrite EQ.
    reflexivity.
  }
  unfold g in EQ1.
  tauto.
Qed.
