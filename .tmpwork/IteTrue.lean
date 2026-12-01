example (a : Nat) : (if True then a else 0) = a := by
  simp only [ite_true]

example (x : Nat) (a b : Nat) : (if x = x then a else b) = a := by
  simp only [ite_true]
