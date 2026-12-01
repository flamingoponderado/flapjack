import Mathlib.Data.List.Basic
#check @beq_iff_eq
#check @Nat.beq_eq
example (k n : Nat) (hb : (k == n) = true) : k = n := by
  simpa using hb
