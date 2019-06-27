Inductive Option : Set :=
| Fail : Option
| Ok : bool -> Option.

Definition get : forall x:Option, x <> Fail -> bool.
refine (
    fun x =>
      match x return x <> Fail -> bool with
      | Fail => _
      | Ok b => fun _ => b
      end
  ).
intros. contradiction.
Defined.