(** * The Running Example in 
    
    "Foundational Proof Checkers with Small Witnesses" by Wu et al. 

*)

Require Import ZArith.

(** ** Axiliary predicates *)
Definition isEven (n:nat) : Prop := 
  exists n', n = 2*n'.

Definition isOdd (n:nat) : Prop :=
  exists n', n = 2*n' + 1.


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
Definition value: Type := nat.
Definition state: Type := var -> value -> Prop.
Definition declTyp: Type := state -> Prop.
Definition expTyp: Type := state -> value -> Prop.
Definition progTyp: Type := value -> Prop.

(** The denotations *)

(* Local Open Scope Z_scope. *)

Fixpoint denoteExp (e: exp) : expTyp :=
  match e with
  | Var x => fun s v => s x v
  | Const n => fun s v => v = n
  | Add e1 e2 => 
    fun s v => exists v1 v2, (denoteExp e1 s v1) 
                    /\ (denoteExp e2 s v2)
                    /\ v = v1 + v2
  end.

Fixpoint denoteDecl (d:decl) : declTyp :=
  match d with
  | NoDecl => fun s => True
  | LetDecl x e d' =>
    fun s => (forall v, denoteExp e s v -> s x v)
          /\ denoteDecl d' s
  end.

Fixpoint denoteProg (p:prog) : progTyp :=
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

Definition safe (p:prog) : Prop :=
  match p with
  | Prog d e =>
    forall s, denoteDecl d s -> exists v, denoteExp e s v /\ isEven v
  end.

(** ** Type rules *)

(** Denotation of types *)
Definition denoteTyp (t:typ) : nat -> Prop :=
  match t with
  | Even => isEven
  | Odd => isOdd
  end.


(** Typing judgements *)

Definition addType (t1 t2:typ) : typ :=
  match t1,t2 with
  | Even,Even => Even
  | Odd,Odd => Even
  | _,_ => Odd
  end.

Definition env := var -> option typ.

Definition emptyEnv: env := fun v => None.

Definition updateEnv (x:var) (t:typ) (env:env) :=
  fun y => if beq_nat x y 
         then Some t
         else env y.

Inductive typingExp: env -> exp -> typ -> Prop :=
| typingConstEven: forall n env, isEven n -> typingExp env (Const n) Even
| typingConstOdd: forall n env, isOdd n -> typingExp env (Const n) Odd
| typingVar: forall env t x, (env x) = Some t -> typingExp env (Var x) t
| typingAdd: forall env e1 e2 t1 t2,
       typingExp env e1 t1
    -> typingExp env e2 t2
    -> typingExp env (Add e1 e2) (addType t1 t2).


Inductive typingDecl: env -> decl -> exp -> typ -> Prop :=
| typingDeclNon: forall env e t,
       typingExp env e t
    -> typingDecl env NoDecl e t
| typingDeclLet: forall env e1 t1 x e2 t2 d env',
       typingExp env e1 t1
    -> env' = updateEnv x t1 env
    -> typingDecl env' d e2 t2
    -> typingDecl env (LetDecl x e1 d) e2 t2.

Inductive typingProg: prog -> typ -> Prop :=
| TypingProg: forall d e t, 
       typingDecl emptyEnv d e t 
    -> typingProg (Prog d e) t.

(** Safety based on syntactic typing rules *)
Definition syn_safe (p: prog) : Prop :=
  typingProg p Even.

(** ** The soundness of syntactic safety *)

Theorem syn_safe_sound: forall p,
    syn_safe p -> safe p.
Abort.