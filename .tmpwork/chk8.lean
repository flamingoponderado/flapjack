import Flapjack.Misc.List
example (q c n : Nat) : q * n - c * n = (q - c) * n := by rw [Nat.mul_sub_left_distrib]
example (q c n : Nat) : q * n - c * n = (q - c) * n := by rw [← Nat.mul_sub_left_distrib]
