(* Basic Block module type *)
Module Type BLOCK.

Parameter block:Type.

Parameter succ: block -> block.

End BLOCK.

(* Memory signature *)
Module Type MEM.

Parameter block:Type.

End MEM.

(* An example using BLOCK and MEM with sharining constraints *)
Module CMinorSel(B: BLOCK) (M: MEM with Definition block := B.block).

Definition succ2 (b:M.block) := B.succ (B.succ b).

End CMinorSel.


Module Mem(B: BLOCK) <: MEM.

  Definition block := B.block.

End Mem.

Module CMinorSel'(B:BLOCK).

Module M := Mem(B).
Module C := CMinorSel(B)(M).
Include C.

End CMinorSel'.

Module Block <: BLOCK.

Definition block := nat.
Definition succ b := 1 + b.

End Block.

Module CM := CMinorSel'(Block).

Eval cbn in (CM.succ2 2).
