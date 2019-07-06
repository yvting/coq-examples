(** * The Running Example in 
    
    "Foundational Proof Checkers with Small Witnesses" by Wu et al. 

*)

Require Import ZArith.

Ltac inv H := inversion H; subst.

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

(** ** Typing rules *)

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

Lemma updateEnvEq: forall t env x, updateEnv x t env x = Some t.
Proof.
  intros. unfold updateEnv.
  rewrite <- beq_nat_refl. auto.
Qed.

Lemma updateEnvNeq: forall t env x x', x <> x' -> updateEnv x t env x' = env x'.
Proof.
  intros. unfold updateEnv.
  rewrite <- Nat.eqb_neq in H. 
  rewrite H. auto.
Qed.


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
Definition synSafe (p: prog) : Prop :=
  typingProg p Even.


(** ** Denotation of typing judgements *)
Definition denoteEnv (e :env) (s:state) : Prop :=
  forall x t, e x = Some t 
         -> exists v, s x v /\ denoteTyp t v.

Definition denoteTypingExp {env e t} (_: typingExp env e t) : Prop :=
  forall s, denoteEnv env s 
       -> exists v, denoteExp e s v /\ denoteTyp t v.

Definition denoteTypingDecl {env d e t} (_: typingDecl env d e t) : Prop :=
  forall s, denoteEnv env s 
       -> denoteDecl d s 
       -> exists v, denoteExp e s v /\ denoteTyp t v.

Definition denoteTypingProg {p t} (_: typingProg p t) : Prop :=
  let '(Prog d e) := p in
  forall s, denoteDecl d s 
       -> exists v, denoteExp e s v /\ denoteTyp t v.


(** ** Soundness of typing rules *)

Lemma isEvenAdd : forall v1 v2,
    isEven v1 -> isEven v2 -> isEven (v1 + v2).
Proof.
  unfold isEven. 
  intros v1 v2 [n1 E1] [n2 E2]. subst.
  exists (n1+n2). omega.
Qed.

Lemma isEvenOddAdd: forall v1 v2,
    isEven v1 -> isOdd v2 -> isOdd (v1 + v2).
Proof.
  unfold isEven,isOdd.
  intros v1 v2 [n1 E1] [n2 E2]. subst.
  exists (n1 + n2). omega.
Qed.


Lemma isOddEvenAdd: forall v1 v2,
    isOdd v1 -> isEven v2 -> isOdd (v1 + v2).
Proof.
  unfold isEven,isOdd.
  intros v1 v2 [n1 E1] [n2 E2]. subst.
  exists (n1 + n2). omega.
Qed.

Lemma isOddAdd: forall v1 v2,
    isOdd v1 -> isOdd v2 -> isEven (v1 + v2).
Proof.
  unfold isOdd, isEven. 
  intros v1 v2 [n1 E1] [n2 E2]. subst.
  exists (n1+n2+1). omega.
Qed.
  

Lemma denoteAddType: forall v1 t1 v2 t2,
       denoteTyp t1 v1 -> denoteTyp t2 v2 
    -> denoteTyp (addType t1 t2)  (v1 + v2).
Proof.
  intros v1 t1 v2 t2 DT1 DT2.
  destruct t1,t2; simpl in *; auto.
  - apply isEvenAdd; auto.
  - apply isEvenOddAdd; auto.
  - apply isOddEvenAdd; auto.
  - apply isOddAdd; auto.
Qed.
    
Lemma typingExpSound : forall env e t
  (p: typingExp env e t), denoteTypingExp p.
Proof.
  induction e; simpl.
  - (* Typing var *)
    intros t TE. inv TE.
    red. simpl. 
    intros s DEnv. red in DEnv.
    apply DEnv. auto.
  - (* Typing const *)
    intros t TE. inv TE.
    + red. simpl. 
      intros s DEnv.
      eauto.
    + red. simpl.
      intros s DEnv.
      eauto.
  - (* Typing add *)
    intros t TE. inv TE.
    red. simpl.
    intros s DEnv.
    generalize (IHe1 _ H2). intro DTE1.
    generalize (IHe2 _ H4). intro DTE2.
    red in DTE1; red in DTE2.
    generalize (DTE1 _ DEnv). intros (v1 & DE1 & DT1).
    generalize (DTE2 _ DEnv). intros (v2 & DE2 & DT2).
    exists (v1 + v2). split; eauto.   
    eapply denoteAddType; eauto.
Qed.


Lemma denoteEnvUpdate: forall env (s:state) x v t,
       s x v 
    -> denoteTyp t v 
    -> denoteEnv env s
    -> denoteEnv (updateEnv x t env) s.
Proof.
  intros env s x v t ST DT DEnv.
  red. intros x1 t1 UPD.
  destruct (Nat.eq_dec x x1).
  - subst. simpl in UPD.


    rewrite updateEnvEq in UPD. inv UPD.
    eauto.

  - erewrite updateEnvNeq in UPD; eauto.
Qed.


Lemma typingDeclSound : forall d env e t
  (p: typingDecl env d e t), denoteTypingDecl p.
Proof.
  induction d; simpl.
  - (* Typing Decl Non *)
    intros env e t TD.
    inv TD.
    red. simpl. 
    intros s DEnv TT.
    eapply typingExpSound; eauto.
  - (* Typing Decl Let *)
    intros env e1 t TD.
    inv TD.
    red. intros s DEnv DD.
    simpl in DD. destruct DD as [DES DD].
    eapply IHd; eauto.
    generalize (typingExpSound _ _ _ H3). 
    intros DTE. red in DTE.
    specialize (DTE _ DEnv). destruct DTE as [v1 [DE DT]].
    specialize (DES _ DE).
    eapply denoteEnvUpdate; eauto.
Qed.


Lemma denoteEnvEmpty : forall s, denoteEnv emptyEnv s.
Proof.
  intros. red. 
  intros x t H.
  unfold emptyEnv in H. congruence.
Qed.

Lemma typingProgSound: forall p t
  (p': typingProg p t), denoteTypingProg p'.
Proof.
  intros p t TP.
  inv TP.
  specialize (typingDeclSound _ _ _ _ H). intro DTD.
  red in DTD. red.
  intros s DD. 
  eapply DTD; eauto.
  apply denoteEnvEmpty.
Qed.


(** ** The soundness of syntactic safety *)
Theorem syn_safe_sound: forall p,
    synSafe p -> safe p.
Proof.
  intros p H. red in H.
  generalize (typingProgSound _ _ H).
  intros DP. red in DP.
  destruct p. simpl. simpl in DP. auto.
Qed.

  
  
