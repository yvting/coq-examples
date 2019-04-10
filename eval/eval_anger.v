(** * Code from the blog post
      http://gallium.inria.fr/blog/coq-eval/ *)

Require Import ZArith.

Open Scope Z_scope.

Definition t := {n:Z | (n > 1) }.

Program Definition two : t := 2.
Next Obligation.
  omega.
Qed.

Program Definition succ (n:t) : t 
  := n+1.
Next Obligation.
  destruct n; simpl. omega.
Qed.

Compute (succ two).

Compute (proj1_sig (succ two)).


Require Import Eqdep_dec.

Program Definition t_eq (x y:t) 
  : {x=y} + {x<>y} := 
if Z.eq_dec (proj1_sig x) (proj1_sig y) then
  left _
else
  right _.
Next Obligation.
  destruct x as [x Px], y as [y Py].
  simpl in H. subst y.
  f_equal. apply UIP_dec.
  decide equality.
Qed.
Next Obligation.
  red. intros. elim H. congruence.
Qed.

Compute (t_eq two two).
Compute (if t_eq two two then 1 else 2).


(** ** Problem with 'decide equality' *)
Definition t_list_eq: forall (x y: list t), {x=y} + {x<>y}.
Proof. decide equality. apply t_eq. Qed.

Compute (if t_list_eq (two::nil) (two::nil) then 1 else 2).

Definition bad_t_list_eq: forall (x y: list t), {x=y} + {x<>y}.
Proof.
  induction x as [| xh xt]; destruct y as [| yh yt].
  - left; auto.
  - right; congruence.
  - right; congruence.
  - destruct (t_eq xh yh).
    + subst yh.
      destruct (IHxt yt).
      * left; congruence.
      * right; congruence.
    + right; congruence.
Defined.

Compute (if bad_t_list_eq (two::nil) (two::nil) then 1 else 2).

Definition good_t_list_eq: forall (x y: list t), {x=y} + {x<>y}.
Proof.
  induction x as [| xh xt]; destruct y as [| yh yt].
  - left; auto.
  - right; congruence.
  - right; congruence.
  - destruct (t_eq xh yh).
    + destruct (IHxt yt).
      * left; congruence.
      * right; congruence.
    + right; congruence.
Defined.

Compute (if good_t_list_eq (two::nil) (two::nil) then 1 else 2).
