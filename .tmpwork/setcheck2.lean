import Mathlib.Data.Set.Defs
example (A B : Set Nat) : A ⊆ B := by intro x hx; exact hx
example (A B : Set Nat) : A ∪ B = B ∪ A := by ext x; simp [Set.mem_union, or_comm]
