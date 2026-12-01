import Mathlib.Data.List.Basic
example {α : Type} (x k : Nat) (as : List α) (hcond : k ≤ x ∧ x < as.length + 1 + k) :
    k + 1 ≤ x ∧ x < as.length + (k + 1) := by
  have h1 : k ≤ x := hcond.1
  have h2 : x < as.length + 1 + k := hcond.2
  omega
example {α : Type} (n : Nat) (l : List α) (h : α) (t : List α) :
    (List.take n l).length = n := by
  rw [List.length_take, Nat.min_eq_left]
  omega
