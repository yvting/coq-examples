(* Development related coq equality at
 * http://poleiro.info/posts/2018-01-26-equality-in-coq.html
 *)

Definition rewriting (T: Type) (P: T -> Prop) (x y: T) 
           (p: x = y) (H: P x) : P y :=
  match p in _ = z return P z with
  | eq_refl => H
  end.

Definition etrans {T} {x y z: T} (p: x = y) (q: y = z) : x = z :=
  match p in _ = w return w = z -> x = z with
  | eq_refl => fun q' => q'
  end q.

Definition esym {T} {x y: T} (p: x = y) : y = x :=
  match p in _ = z return z = x with
  | eq_refl => eq_refl
  end.

Definition eq_Sn_m (n m: nat) (p: S n = m) :=
  match p in _ = k return match k with
                          | 0 => False
                          | S m' => n = m'
                          end with
  | eq_refl => eq_refl
  end.

Definition succ_not_zero n : S n <> 0 :=
  eq_Sn_m n 0.

Definition succ_inj n m : S n = S m -> n = m :=
  eq_Sn_m n (S m).


Section Irrelevance.

Variable T : Type.
Implicit Types x y : T.

Definition almost_irrelevance :
  (forall x (p : x = x), p = eq_refl x) ->
  (forall x y (p q : x = y), p = q) :=
  fun H x y p q =>
    match q in _ = z return forall p' : x = z, p' = q with
    | eq_refl => fun p' => H x p'
    end p.

Fail Definition irrelevance x (p : x = x) : p = eq_refl x :=
  match p in _ = y return p = eq_refl x with
  | eq_refl => eq_refl
  end.

Hypothesis eq_dec : forall x y, x = y \/ x <> y.

Definition normalize {x y} (p : x = y) : x = y :=
  match eq_dec x y with
  | or_introl e => e
  | or_intror _ => p
  end.

Lemma normalize_const {x y} (p q : x = y) : normalize p = normalize q.
Proof. 
  unfold normalize. destruct (eq_dec x y).
  auto.
  contradiction.
Qed.

Notation "p * q" := (etrans p q).

Notation "p ^-1" := (esym p)
  (at level 3, left associativity, format "p ^-1").

Definition denormalize {x y} (p : x = y) := 
  p * (normalize (eq_refl y))^-1.

Definition etransK x y (p : x = y) : p * p^-1 = eq_refl x :=
  match p in _ = y return p * p^-1 = eq_refl x with
  | eq_refl => eq_refl (eq_refl x)
  end.

Definition normalizeK x y (p : x = y) :
  normalize p * (normalize (eq_refl y))^-1 = p :=
  match p in _ = y return normalize p * (normalize (eq_refl y))^-1 = p with
  | eq_refl => etransK x x (normalize (eq_refl x))
  end.

Lemma irrelevance x y (p q : x = y) : p = q.
Proof.
  rewrite <- (normalizeK x y p).
  rewrite (normalize_const p q).
  rewrite (normalizeK x y q).
  auto.
Qed.

End Irrelevance.