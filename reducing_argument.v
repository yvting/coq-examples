(** * An example for the case that 'simpl' does not work 
    because of an unexpected selection of the reducing argument *)
Require Import Lists.List.


Open Scope list_scope.

Fixpoint remove_first_n {A:Type} (n:nat) (l: list A) :=
  match n with
  | O => l
  | S n' => 
    match l with 
    | nil => nil
    | h :: t => remove_first_n n' t
    end
end.

Lemma remove_first_0: forall A (l: list A), remove_first_n 0 l = l.
Proof.
  intros. simpl. auto.
Qed.

(** By default, coq use 'l' as the reducing argument. However,
    we want 'n' to be the reducing argument. This is achieved by 
    using the 'struct' directive *)
Fixpoint remove_first_n' {A:Type} (l: list A) (n:nat) {struct n} :=
  match n with
  | O => l
  | S n' => 
    match l with 
    | nil => nil
    | h :: t => remove_first_n' t n'
    end
end.

Lemma remove_first_0': forall A (l: list A), remove_first_n' l 0 = l.
Proof.
  intros. simpl. auto.
Qed.