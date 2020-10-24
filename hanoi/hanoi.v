From Coq Require Import Lists.List.
Import ListNotations.

Record tower {X:Type} := {
  start:  list X;
  temp:   list X;
  finish: list X;
}.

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
