def g : Nat → Bool := fun n => n = 2
def hh : Nat → Bool := fun n => n = 3

example (n : Nat) (a b : Nat) (hs : g n = false) :
    (if (g n = true ∧ hh n = true) then a else b) = b := by
  simp only [hs, Bool.false_eq_true, false_and, ite_false]

example (n : Nat) (a b : Nat) (hs : g n = true) (hv : hh n = false) :
    (if (g n = true ∧ hh n = true) then a else b) = b := by
  simp only [hs, hv, Bool.false_eq_true, true_and, ite_false]

example (n : Nat) (a b : Nat) (hs : g n = true) (hv : hh n = true) :
    (if (g n = true ∧ hh n = true) then a else b) = a := by
  simp only [hs, hv, true_and, ite_true]
