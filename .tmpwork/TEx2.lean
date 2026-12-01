import Flapjack

example (r : Nat ⊕ Nat) (h : (Sum.inr 5 : Nat ⊕ Nat) = r) : ∃ y : Nat, r = .inr y := by
  simp_all

example {α : Type} (a b : α) (h : a = b) : a = b := by
  try exact absurd h (by simp)
  exact h

example {α : Type} (a b : α) (h : a = b) : a = b := by
  all_goals first | exact absurd h (by simp) | exact h
