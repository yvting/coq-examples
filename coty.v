CoInductive ty : Type :=
| a : ty
| arr : ty -> ty -> ty.

CoFixpoint rec_ty (t: ty) : ty :=
  arr (rec_ty t) t.

Definition rec_arr (t1 t2: ty) :=
  rec_ty (arr t1 t2).

