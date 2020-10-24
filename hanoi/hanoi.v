From Coq Require Import Lists.List.
From Coq Require Import Lia.
Import ListNotations.

Lemma app_list_eq_cut_prefix: forall {X:Type} (l1 l2 l1' l2': list X),
    l1 ++ l2 = l1' ++ l2' -> length l1 = length l1' -> 
    l1 = l1' /\ l2 = l2'.
Proof.
  induction l1 as [|h1 l1].
  - cbn. 
    intros. subst.
    symmetry in H0.
    rewrite (length_zero_iff_nil l1') in H0.
    subst.
    split; auto.
  - cbn.
    intros l2 l1' l2' LEQ LENEQ.
    destruct l1'.
    + cbn in *. discriminate.
    + cbn in LEQ.
      inversion LEQ; subst.
      cbn in LENEQ.
      inversion LENEQ; subst.
      generalize (IHl1 _ _ _ H1 H0).
      intros (EQ1 & EQ2).
      subst.
      auto.
Qed.

Record tower {X:Type} := {
  start:  list X;
  temp:   list X;
  finish: list X;
}.

Definition hanoi_spec {X:Type} n (t1 t2: @tower X) : Prop :=
  temp t1 = temp t2 /\
  exists l, n = length l 
       /\ start t1 = l ++ (start t2)
       /\ finish t2 = l ++ (finish t1).


Module Hanoi1.
Fixpoint hanoi {X:Type} (n:nat) (t: @tower X): option (@tower X) :=
  match n with
  | 0 => None
  | 1 => match (start t) with
        | [] => None
        | h :: l => Some {| start := l;
                          temp := (temp t);
                          finish := h :: (finish t)
                       |}
        end
  | S n =>
    match (hanoi n {| start := start t;
                      temp := finish t;
                      finish := temp t; 
                   |}) with
    | None => None
    | Some t' =>
      match (start t') with
      | [] => None
      | h' :: l' => 
        let t'' := {| start := l';
                      temp := finish t';
                      finish := h' :: (temp t');
                   |} 
        in match (hanoi n {| start := temp t'';
                      temp := start t'';
                      finish := finish t'';
                          |}) with
           | None => None
           | Some t''' => Some {| start := temp t''';
                                 temp := start t''';
                                 finish := finish t''';
                              |}
           end
      end
    end
  end.

Eval compute in (hanoi 5 {| start := [1;2;3;4;5];
                            temp := [];
                            finish := [];
                         |}).

Lemma hanoi_correct: forall {X:Type} n (t: @tower X),
  1 <= n <= length (start t) -> 
  exists t', hanoi n t = Some t' /\ hanoi_spec n t t'.
Proof.
  induction n as [|n'].
  - intros. lia.
  - intros t LEN.
    cbn.
    destruct n'.
    destruct (start t) eqn:ST.
    + cbn in LEN. lia.
    + eexists. split; auto.
      red. 
      cbn. split; auto.
      exists [x]. split; auto.
    + set (t' := {| start := start t; 
                    temp := finish t; 
                    finish := temp t 
                 |}) in *.
      assert (LEN': 1 <= S n' <= length (start t')).
      { subst t'. cbn. lia. }
      generalize (IHn' _ LEN').
      intros (t'' & HO & HS).
      rewrite HO.
      red in HS.
      destruct HS as (TPEQ & l & LLEN & STEQ & FNEQ).
      rewrite FNEQ.
      destruct (start t'') eqn:ST.
      * rewrite app_nil_r in STEQ.
        subst.
        subst t'; cbn in *.
        lia.
      * set (t''' := {| start := l ++ finish t';
                        temp := l0; 
                        finish := x :: temp t''; 
                     |}) in *.
        assert (LEN'': 1 <= S n' <= length (start t''')).
        { subst t'''. cbn.
          rewrite app_length.
          lia.
        }
        generalize (IHn' _ LEN'').
        intros (t'''' & HO' & HS').
        rewrite HO'.
        eexists. 
        split; auto.
        red in HS'.
        destruct HS' as (TPEQ' & l' & STEQ'' & STEQ' & FNEQ').
        red. cbn.
        subst t' t'''. 
        clear IHn' HO HO'.
        cbn in *.
        assert (LENEQ: length l = length l') by congruence.
        generalize (app_list_eq_cut_prefix _ _ _ _ STEQ' LENEQ).
        intros (EQ1 & EQ2). subst.
        split; auto.
        rewrite STEQ.
        exists (l' ++ [x]). 
        rewrite app_length. cbn.
        repeat rewrite <- app_assoc; cbn.
        split. lia.
        split; auto.
        rewrite FNEQ'.
        f_equal. f_equal.
        congruence.
Qed.

End Hanoi1.


Module Hanoi2.
  
  Fixpoint hanoi {X:Type} (n:nat) (t: @tower X): option (@tower X) :=
    match n with
    | 0 => Some t
    | S n =>
      match (hanoi n {| start := start t;
                        temp := finish t;
                        finish := temp t; 
                     |}) with
      | None => None
      | Some t' =>
        match (start t') with
        | [] => None
        | h' :: l' => 
          let t'' := {| start := l';
                        temp := finish t';
                        finish := h' :: (temp t');
                     |} 
          in match (hanoi n {| start := temp t'';
                               temp := start t'';
                               finish := finish t'';
                            |}) with
             | None => None
             | Some t''' => Some {| start := temp t''';
                                   temp := start t''';
                                   finish := finish t''';
                                |}
             end
        end
      end
    end.

  Eval compute in (hanoi 5 {| start := [1;2;3;4;5];
                              temp := [];
                              finish := [];
                           |}).

  Lemma hanoi_correct: forall {X:Type} n (t: @tower X),
      n <= length (start t) -> 
      exists t', hanoi n t = Some t' /\ hanoi_spec n t t'.
  Proof.
    induction n as [|n'].
    - intros. cbn.
      eexists; split; auto.
      red. 
      split; eauto.
      exists nil; tauto.
    - intros t LEN.
      cbn.
      + set (t' := {| start := start t; 
                      temp := finish t; 
                      finish := temp t 
                   |}) in *.
        assert (LEN': n' <= length (start t')).
        { subst t'. cbn. lia. }
        generalize (IHn' _ LEN').
        intros (t'' & HO & HS).
        rewrite HO.
        red in HS.
        destruct HS as (TPEQ & l & LLEN & STEQ & FNEQ).
        rewrite FNEQ.
        destruct (start t'') eqn:ST.
        * rewrite app_nil_r in STEQ.
          subst.
          subst t'; cbn in *.
          lia.
        * set (t''' := {| start := l ++ finish t';
                          temp := l0; 
                          finish := x :: temp t''; 
                       |}) in *.
          assert (LEN'': n' <= length (start t''')).
          { subst t'''. cbn.
            rewrite app_length.
            lia.
          }
          generalize (IHn' _ LEN'').
          intros (t'''' & HO' & HS').
          rewrite HO'.
          eexists. 
          split; auto.
          red in HS'.
          destruct HS' as (TPEQ' & l' & STEQ'' & STEQ' & FNEQ').
          red. cbn.
          subst t' t'''. 
          clear IHn' HO HO'.
          cbn in *.
          assert (LENEQ: length l = length l') by congruence.
          generalize (app_list_eq_cut_prefix _ _ _ _ STEQ' LENEQ).
          intros (EQ1 & EQ2). subst.
          split; auto.
          rewrite STEQ.
          exists (l' ++ [x]). 
          rewrite app_length. cbn.
          repeat rewrite <- app_assoc; cbn.
          split. lia.
          split; auto.
          rewrite FNEQ'.
          f_equal. f_equal.
          congruence.
  Qed.
  
End Hanoi2.
