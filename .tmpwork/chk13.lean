import Flapjack.Misc.List
example (q c n : Nat) (h : q - c = q - c - 1 + 1) : (q - c) * n = (q - c - 1) * n + n := by
  conv_lhs => rw [h]
  rw [Nat.add_mul, Nat.one_mul]
example (q c n : Nat) (h : q - c = q - c - 1 + 1) : (q - c) * n = (q - c - 1) * n + n := by
  nth_rewrite 1 [h]
  rw [Nat.add_mul, Nat.one_mul]
