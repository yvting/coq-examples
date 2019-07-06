(** * The Running Example in 
    
    "Foundational Proof Checkers with Small Witnesses" by Wu et al. 

*)

Require Import ZArith.


(** ** Definition of a small language *)

Definition var: Type := nat.

Inductive typ: Type :=
| Even | Odd.

Inductive exp: Type :=
| Var: var -> exp
| Const: nat -> exp
| Add: exp -> exp -> exp.

Delimit Scope exp_scope with exp.

Notation "e1 +++ e2" := 
  (Add e1 e2) (at level 80): exp_scope.

Example add_exp (e1 e2: exp) :=
  (e1 +++ e2)%exp.

Inductive decl: Type :=
| NoDecl: decl
| LetDecl: var -> exp -> decl -> decl.

Notation "'LET' x := y 'IN' decl" := 
  (LetDecl x y decl) (at level 85, right associativity): exp_scope.

Example letexp (v:var) (e:exp) :=
  (LET v := e IN NoDecl)%exp.

Inductive prog: Type :=
| Prog: decl -> exp -> prog.




(** ** The denotational semantics of the language *)

(** The type of the denotations of the syntactic classes *)
Definition Value: Type := nat.
Definition State: Type := var -> Value -> Prop.
Definition DeclTyp: Type := State -> Prop.
Definition ExpTyp: Type := State -> Value -> Prop.
Definition ProgTyp: Type := Value -> Prop.

(** The denotations *)

(* Local Open Scope Z_scope. *)

Fixpoint denoteExp (e: exp) : ExpTyp :=
  match e with
  | Var x => fun s v => s x v
  | Const n => fun s v => v = n
  | Add e1 e2 => 
    fun s v => exists v1 v2, (denoteExp e1 s v1) 
                    /\ (denoteExp e2 s v2)
                    /\ v = v1 + v2
  end.

Fixpoint denoteDecl (d:decl) : DeclTyp :=
  match d with
  | NoDecl => fun s => True
  | LetDecl x e d' =>
    fun s => (forall v, denoteExp e s v -> s x v)
          /\ denoteDecl d' s
  end.

Fixpoint denoteProg (p:prog) : ProgTyp :=
  match p with
  | Prog d e => 
    fun v => forall s, denoteDecl d s -> denoteExp e s v
  end.

(** ** An Example *)
Definition X:var := 1%nat.
Definition Y:var := 2%nat.

Definition prog_exm: prog :=
  Prog 
    (LET X := Const 4 IN
     LET Y := (Var X) +++ (Const 8) IN NoDecl)%exp
    ((Var X) +++ (Var Y))%exp.

Example exm1: denoteProg (prog_exm) 16.
Proof.
  simpl. 
  intros s (S1 & S2 & S3).
  specialize (S1 4 eq_refl).
  specialize (S2 12).
  exists 4,12. split; auto. split.
  apply S2. repeat eexists; eauto.
  simpl. reflexivity.
Qed.


(** ** Safety property of programs *)
Definition isEven (n:nat) : Prop := 
  exists n', n = 2*n'.

Definition safe (p:prog) : Prop :=
  match p with
  | Prog d e =>
    forall s, denoteDecl d s -> exists v, denoteExp e s v /\ isEven v
  end.