import Flapjack.Misc.List
example (q c n : Nat) : q * n - c * n = (q - c) * n := (Nat.mul_sub_left_distrib n q c).symm
example (q c n : Nat) : q * n - c * n = (q - c) * n := by
  simp only [Nat.mul_sub_left_distrib]
