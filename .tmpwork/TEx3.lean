import Flapjack

example {α : Type} (a b : α) (h : a = b) : a = b := by
  all_goals first | exact h | exact absurd h (by simp) | rfl

example {α : Type} (a b : α) (h : a = b) : a = b ∧ True := by
  constructor
  · exact h
  · trivial
