import Flapjack.Misc.List
#check @Nat.add_sub_assoc
#check @Nat.sub_sub
namespace Flapjack

theorem modComplement (n q a : Nat) (h1 : 0 < n) (h2 : 0 < q) (ha : a < q * n) :
    (q * n - a) % n = (n - a % n) % n := by
  have hlt : a % n < n := Nat.mod_lt a h1
  obtain ⟨c, hc⟩ : ∃ c, a = c * n + a % n :=
    ⟨a / n, by rw [Nat.mul_comm]; exact (Nat.div_add_mod a n).symm⟩
  have hcq : c < q := by
    have h : c * n < q * n := by omega
    exact Nat.lt_of_mul_lt_mul_right h
  have hmul : q * n - c * n = (q - c) * n := (Nat.mul_sub_right_distrib q c n).symm
  have hle : a % n ≤ n := Nat.le_of_lt hlt
  have hsplit : (q - c) * n - a % n = (q - c - 1) * n + (n - a % n) := by
    have hqc : q - c = (q - c - 1) + 1 := by omega
    have h1' : (q - c) * n = (q - c - 1) * n + n := by
      conv_lhs => rw [hqc]
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1', Nat.add_sub_assoc hle]
  have hgoal : q * n - a = (q - c - 1) * n + (n - a % n) := by
    conv_lhs => rw [hc]
    rw [Nat.add_sub_assoc hle, hmul, hsplit]
  rw [hgoal, Nat.add_mul_mod_self_left]

theorem modMinus (p k n : Nat) (h1 : 0 < p) (h2 : 0 < k) :
    (p * k - n % (p * k)) % k = (k - n % k) % k := by
  have hpk : 0 < p * k := Nat.mul_pos h1 h2
  rw [modComplement k p (n % (p * k)) h2 h1 (Nat.mod_lt n hpk)]
  rw [Nat.mod_mod_of_dvd n ⟨p, Nat.mul_comm p k⟩]

end Flapjack
