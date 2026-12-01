import Mathlib.Data.Set.Insert
#check @Set.mem_insert_iff
#check @Set.mem_insert
example {β : Type} (y : β) (t : Set β) : y ∈ (insert y t : Set β) := by
  simp
example {β : Type} (y : β) (t : Set β) (z : β) : z ∈ (insert y t : Set β) → z = y ∨ z ∈ t := by
  intro h
  simpa using h
