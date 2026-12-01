import Mathlib.Data.List.Basic
#check @Nat.mul_pred_left
#check @Nat.mul_pred_right
#check @Nat.mul_sub_left_distrib
#check @Nat.sub_add_cancel
example (n : Nat) : n * (n - 1) + 2 * n = (n + 1) * n := by
  rw [Nat.mul_pred_left, Nat.mul_add]
  omega
