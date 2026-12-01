example (o : Option Nat) :
    (match o with | some x => x + 1 | none => 0) = (match o with | none => 0 | some x => x + 1) := rfl
