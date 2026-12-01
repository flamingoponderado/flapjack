example (c : Prop) [Decidable c] (a b : Nat × Nat) (h : ¬ c) :
    ((if c then a else b).1, (if c then a else b).2) = ((if c then a else b).1, (if c then a else b).2) := by
  rw [if_neg h]

example (c : Prop) [Decidable c] (a b : Nat × Nat) (h : c) :
    ((if c then a else b).1, (if c then a else b).2) = ((if c then a else b).1, (if c then a else b).2) := by
  rw [if_pos h]
