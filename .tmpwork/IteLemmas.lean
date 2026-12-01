example (a b : Nat) : (if False then a else b) = b := by
  simp only [ite_false]

example (a b : Nat) : (if False ∧ True then a else b) = b := by
  simp only [false_and, ite_false]

example (a b : Nat) : (if True ∧ False then a else b) = b := by
  simp only [true_and, ite_false]

example (a b : Nat) : (if True ∧ True then a else b) = a := by
  simp only [true_and, ite_true]

example (x : Nat) (a b : Nat) : (if x = x then a else b) = a := by
  simp only [if_pos rfl]
