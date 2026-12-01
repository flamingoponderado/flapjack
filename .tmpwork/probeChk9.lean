import Mathlib.Data.List.Basic
#check @Nat.le_mul_self
example (n : Nat) : n * (n - 1) + 2 * n = (n + 1) * n := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_mul, Nat.one_mul]
  have hn : n ≤ n * n := Nat.le_mul_self n
  omega
