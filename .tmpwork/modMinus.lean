import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

example {p k n : Nat} (hp : 0 < p) (hk : 0 < k) :
    (p * k - n % (p * k)) % k = (k - n % k) % k := by
  have hlt : n % (p * k) < p * k := Nat.mod_lt _ (Nat.mul_pos hp hk)
  have hmodk : n % (p * k) % k = n % k := by
    rw [Nat.mul_comm p k]
    exact Nat.mod_mul_right_mod n k p
  rw [← hmodk]
  set m := n % (p * k) with hmdef
  set d := m / k with hd
  have hdecomp : m = k * d + m % k := by
    rw [hd]
    exact (Nat.div_add_mod m k).symm
  have hq : d < p := by
    rw [hd, Nat.div_lt_iff_lt_mul hk]
    exact hlt
  rcases Nat.eq_zero_or_pos (m % k) with hr | hr
  · have hm0 : m = k * d := by rw [hdecomp, hr, Nat.add_zero]
    have hL : p * k - m = k * (p - d) := by
      conv_lhs => rw [hm0, Nat.mul_comm p k]
      rw [← Nat.mul_sub_left_distrib]
    rw [hL, Nat.mul_mod_right, hr, Nat.sub_zero, Nat.mod_self]
  · have hrlt : m % k < k := Nat.mod_lt _ hk
    have hpd : p - d = (p - d - 1) + 1 := by omega
    have hL : p * k - m = k * (p - d - 1) + (k - m % k) := by
      calc p * k - m = k * p - (k * d + m % k) := by
              conv_lhs => rw [hdecomp, Nat.mul_comm p k]
        _ = k * p - k * d - m % k := by rw [Nat.sub_sub]
        _ = k * (p - d) - m % k := by rw [← Nat.mul_sub_left_distrib]
        _ = (k * (p - d - 1) + k) - m % k := by
              conv_lhs => rw [hpd, Nat.mul_succ]
        _ = k * (p - d - 1) + (k - m % k) := by
              rw [Nat.add_sub_assoc (Nat.le_of_lt hrlt)]
    rw [hL, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
