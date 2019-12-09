CoInductive stream (A:Type) : Type :=
| cons: A -> stream A -> stream A.

CoFixpoint zeros : stream nat :=
  cons nat 0 zeros.

Compute zeros.