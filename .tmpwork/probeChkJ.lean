import Mathlib.Data.Set.Basic
example {β : Type} (y : β) (t : Set β) : insert y t y := by
  simp
example {β : Type} (y : β) (t : Set β) (z : β) : z ∈ insert y t → z = y ∨ z ∈ t := by
  intro h
  simp only [Set.mem_insert_iff] at h
  exact h
