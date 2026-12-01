import Mathlib.Data.List.Basic
example (n : Nat) : n * (n - 1) + 2 * n = (n + 1) * n := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_mul, Nat.one_mul]
  omega
