import Mathlib.Data.Set.Insert
example {β : Type} (y : β) (t : Set β) (v : β) (h : v = y) : v ∈ (insert y t : Set β) := by
  rw [Set.mem_insert_iff]
  exact Or.inl h
example {β : Type} (y : β) (t : Set β) (v : β) (h : t v) : v ∈ (insert y t : Set β) := by
  rw [Set.mem_insert_iff]
  exact Or.inr h
example {β : Type} (y : β) (t : Set β) : y ∈ (insert y t : Set β) := by
  exact Set.mem_insert y t
