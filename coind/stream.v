CoInductive stream (A:Type) : Type :=
| cons: A -> stream A -> stream A.

CoFixpoint zeros : stream nat :=
  cons nat 0 zeros.

Compute zeros.

Section map.
  Variable A B: Type.
  Variable f : A -> B.

  CoFixpoint map (a:A) (s: stream A) : stream A :=
    cons A a (map a s).

  Definition p a s := 
    (cofix map_ (a:A) (s: stream A) : stream A :=
      cons A a (map_ a s)) a s.

End map.
