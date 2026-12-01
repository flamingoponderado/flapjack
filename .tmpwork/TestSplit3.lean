example (A B C : Nat) (D : Nat → Nat) (st : Nat) :
    (match (some (5:Nat), st) with
     | (none, x) => A
     | (some 0, x) => B
     | (some 1, x) => C
     | (r, x) => D r) = D 5 := by
  split

example (A B C : Nat) (D : Nat → Nat) (st : Nat) :
    (match (some (5:Nat), st) with
     | (none, x) => A
     | (some 0, x) => B
     | (some 1, x) => C
     | (r, x) => D r) = D 5 := by
  simp only []
