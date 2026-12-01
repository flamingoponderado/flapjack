import Flapjack.Misc.List
#check @Nat.sub_mod
#check @Nat.mod_eq_zero_of_dvd
#check @Nat.mod_eq_sub_mod
namespace Flapjack

theorem modComplement (n q a : Nat) (h1 : 0 < n) (h2 : 0 < q) (ha : a < q * n) :
    (q * n - a) % n = (n - a % n) % n := by
  have hle : a ≤ q * n := Nat.le_of_lt ha
  rw [Nat.sub_mod hle]
  rw [Nat.mod_eq_zero_of_dvd ⟨q, Nat.mul_comm q n⟩]
  rw [Nat.zero_add]

theorem modMinus (p k n : Nat) (h1 : 0 < p) (h2 : 0 < k) :
    (p * k - n % (p * k)) % k = (k - n % k) % k := by
  have hpk : 0 < p * k := Nat.mul_pos h1 h2
  rw [modComplement k p (n % (p * k)) h2 h1 (Nat.mod_lt n hpk)]
  rw [Nat.mod_mod_of_dvd n ⟨p, Nat.mul_comm p k⟩]

end Flapjack
