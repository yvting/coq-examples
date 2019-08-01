Fixpoint f (n : nat) := let a := f n in 0.
Eval cbn in f 0.
Fail Eval cbv in f 0.