import Mathlib.Data.Set.Card

example (s : Nat → Prop) : True := by
  let t : Set Nat := s
  have hfin : t.Finite := by sorry
  have hmem : 3 ∉ t := by sorry
  trivial

example (f : Nat → Prop) : Set.Finite (f : Set Nat) := by sorry
