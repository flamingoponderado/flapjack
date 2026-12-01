import Flapjack.Misc.List
#check @Nat.sub_mul
#check @Nat.mul_sub_right_distrib
example (q c n : Nat) : q * n - c * n = (q - c) * n := by
  rw [Nat.mul_comm q n, Nat.mul_comm c n, Nat.mul_comm (q - c) n]
  rw [Nat.sub_mul]
