import Mathlib.Data.Set.Insert
example (s : Set Nat) : (3 : Nat) ∈ insert 3 s := by simp
example (s : Set Nat) : insert 3 s 3 := by simp
example (s : Set Nat) : (3 : Nat) ∈ insert 3 s := by rw [Set.mem_insert_iff]; exact Or.inl rfl
