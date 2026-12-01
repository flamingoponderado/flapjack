theorem foo := Nat.add_comm
example : 1 + 2 = 2 + 1 := by simp only [foo]
