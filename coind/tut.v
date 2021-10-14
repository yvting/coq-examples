From Coq Require Import Lists.List.
Import ListNotations.

CoInductive Llist (A:Set) : Set :=
| Lnil: Llist A
| Lcons: A -> Llist A -> Llist A.

CoInductive stream (A:Set) : Set :=
| Cons : A -> stream A -> stream A.

CoInductive Ltree (A:Set) : Set :=
| Lleaf: Ltree A
| Lnode: A -> Ltree A -> Ltree A.

Arguments Cons {A}.
Arguments Lcons {A}.

Definition l123 := Lcons 1 (Lcons 2 (Lcons 3 (Lnil nat))).

Fixpoint list_to_llist (A:Set) (l: list A) {struct l} : Llist A :=
  match l with
  | nil => Lnil A
  | a :: tl => Lcons a (list_to_llist A tl)
  end.

Definition l123' := list_to_llist _ [1;2;3].

CoFixpoint ones : stream nat := Cons 1 ones.

CoFixpoint lones : Llist nat := Lcons 1 lones.

Fixpoint map (A B:Set) (f: A -> B) (l: list A) {struct l} : list B :=
  match l with
  | nil => nil
  | a :: tl => (f a) :: (map A B f tl)
  end.

CoFixpoint lmap (A B:Set) (f: A -> B) (l: Llist A) : Llist B :=
  match l with
  | Lnil _ => Lnil B
  | Lcons a tl => Lcons (f a) (lmap A B f tl)
  end.

Eval simpl in lones.
Eval simpl in 
    match lones with 
    | Lnil _  => 0
    | Lcons a _ => a
    end.

Definition Llist_decompose (A:Set) (l: Llist A) : Llist A :=
  match l with 
  | Lnil _ => Lnil A
  | Lcons a tl => Lcons a tl
  end.

Theorem Llist_dec_thm : forall (A:Set) (l:Llist A), 
    l = Llist_decompose _ l.
Proof.
  intros. 
  destruct l; simpl; trivial.
Qed.

Theorem lones_cons : lones = Lcons 1 lones.
Proof.
  pattern lones at 1.
  rewrite Llist_dec_thm.
  simpl.
  trivial.
Qed.

CoInductive bisimilar (A:Set) : Llist A -> Llist A -> Prop :=
| bisim0: bisimilar A (Lnil A) (Lnil A)
| bisim1: forall a l l', bisimilar A l l' -> bisimilar A (Lcons a l) (Lcons a l').

Theorem lmap_bi: forall (A:Set) (l: Llist A), 
    bisimilar A (lmap A A (fun x:A => x) l) l.
Proof.
  cofix BS.
  intros.
  rewrite (Llist_dec_thm _ (lmap A A (fun x : A => x) l)).
  destruct l; simpl.
  - constructor.
  - constructor. apply BS.
Qed.
