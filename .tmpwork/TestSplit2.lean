example (b : Bool) (A B : Option Nat) (s : Nat) :
    ((if b = true then (A, s) else (B, s)).1) ≠ some 3 := by
  split
  · intro h; exact h
  · intro h; exact h
