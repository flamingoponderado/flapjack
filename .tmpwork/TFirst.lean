import Flapjack

example (n : Nat) (h : n = 0 ∨ n = 1) : n = 0 ∨ n = 1 := by
  repeat' (first | split | simp_all)

example {α : Type} (a b : α) (h : a = b) : a = b := by
  first
  | exact h
  | rfl

example {α : Type} (a b : α) (h : a = b) : a = b := by
  first | exact h | rfl
