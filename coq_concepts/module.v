Import Init.Datatypes.

Module M.

Definition T:= nat.

Definition x:= 0.

Definition y: bool.
  exact true.
Defined.

End M.


Print M.x.


Module Type SIG.

  Parameter T: Set.
  
  Parameter x: T.

End SIG.


Module N : SIG with Definition T := nat  :=  M.

Print N.T.
Print N.x.
Fail Print N.y.


Module Type SIG'.

  Definition T: Set := nat.

  Parameter x: T.

End SIG'.


Module N' : SIG' := M.
Print N'.T.
Print N'.x.
Fail Print N'.y.


Module P <: SIG := M.
Print P.y.


Module Two (X Y: SIG).

Definition T := prod X.T Y.T.
Definition x := (X.x, Y.x).

End Two.

Module Q := Two M N.

Definition v := Eval compute in (fst Q.x + snd Q.x).


Module Type SIG2.

  Declare Module M1 : SIG.

  Module M2 <: SIG.

    Definition T := M1.T.
    Parameter x : T.

  End M2.

End SIG2.


Module Mod <: SIG2.

  Module M1.
    
    Definition T := nat.
    Definition x := 1.

  End M1.

  Module M2 := M.

End Mod.


