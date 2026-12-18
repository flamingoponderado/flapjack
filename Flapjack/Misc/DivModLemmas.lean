module

public import Flapjack.HolRef
public import Mathlib.Tactic

@[expose] public section

/-! `miscScript.sml` natural-number `DIV`/`MOD` lemmas cited by the
Pancake-to-target proof. HOL `num` is `Nat` (truncated subtraction, `DIV`/`MOD`
by zero as in Lean). -/
namespace Flapjack.Misc.DivModLemmas

/-- Full original `MOD_SUB_LEMMA`:
`n MOD k = 0 /\ m MOD k = 0 /\ 0 < k ==> (n - m) MOD k = 0`. -/
@[hol "cakeml/misc/miscScript.sml" "MOD_SUB_LEMMA"]
theorem modSubLemma {n m k : Nat} (h : n % k = 0 ∧ m % k = 0 ∧ 0 < k) :
    (n - m) % k = 0 :=
  Nat.mod_eq_zero_of_dvd
    (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero h.2.1))

/-- Full original `IMP_MULT_DIV_LESS`: `m <> 0 /\ d < k ==> m * (d DIV m) < k`. -/
@[hol "cakeml/misc/miscScript.sml" "IMP_MULT_DIV_LESS"]
theorem impMultDivLess {m d k : Nat} (h : m ≠ 0 ∧ d < k) : m * (d / m) < k :=
  Nat.lt_of_le_of_lt (Nat.mul_div_le d m) h.2

/-- Full original `DIV_LESS_DIV`:
`n MOD k = 0 /\ m MOD k = 0 /\ n < m /\ 0 < k ==> n DIV k < m DIV k`. -/
@[hol "cakeml/misc/miscScript.sml" "DIV_LESS_DIV"]
theorem divLessDiv {n m k : Nat} (h : n % k = 0 ∧ m % k = 0 ∧ n < m ∧ 0 < k) :
    n / k < m / k := by
  obtain ⟨hn, hm, hlt, hk⟩ := h
  have en : k * (n / k) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)
  have em : k * (m / k) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
  rw [← en, ← em] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Full original `MOD_2EXP_0_EVEN`: a number divisible by `2 ** x` with
positive `x` is even. HOL's `MOD_2EXP x y` is `y MOD 2 ** x` and `EVEN y` is
the `y % 2 = 0` rendering. -/
@[hol "cakeml/misc/miscScript.sml" "MOD_2EXP_0_EVEN"]
theorem modTwoPowZeroEven (x y : Nat) (h : 0 < x ∧ y % 2 ^ x = 0) :
    y % 2 = 0 := by
  obtain ⟨hx, h⟩ := h
  have hdvd : 2 ^ x ∣ y := Nat.dvd_of_mod_eq_zero h
  have h2 : 2 ∣ 2 ^ x := by simpa using Nat.pow_dvd_pow 2 hx
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨d, hd⟩ := h2
  exact Nat.mod_eq_zero_of_dvd ⟨d * c, by rw [hc, hd, Nat.mul_assoc]⟩

/-- Full original `MOD_MINUS`: complementing modulo a multiple of `k` agrees
with complementing modulo `k`. -/
@[hol "cakeml/misc/miscScript.sml" "MOD_MINUS"]
theorem modMinus {p k n : Nat} (h : 0 < p ∧ 0 < k) :
    (p * k - n % (p * k)) % k = (k - n % k) % k := by
  obtain ⟨hp, hk⟩ := h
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

/-- Full original `DIV_EQ_DIV_IMP`: equal quotients of a positive divisor force
    different remainders. -/
@[hol "cakeml/misc/miscScript.sml" "DIV_EQ_DIV_IMP"]
theorem divEqDivImp {n n' d : Nat} (h : 0 < d ∧ n ≠ n' ∧ n / d * d = n' / d * d) :
    n % d ≠ n' % d := by
  obtain ⟨hd, hne, heq⟩ := h
  intro hmod
  have h1 := Nat.mod_add_div n d
  have h2 := Nat.mod_add_div n' d
  have hdmul : d * (n / d) = d * (n' / d) := by
    rw [Nat.mul_comm d (n / d), Nat.mul_comm d (n' / d)]
    exact heq
  omega

/-- Original `MOD_MULT_MOD` (`arithmeticScript.sml`, re-exported through
`miscScript.sml`): reducing modulo `n * m` and then modulo `n` is reducing
modulo `n` directly.  HOL's two positivity conjuncts are vacuous here, so the
conjunct premise is kept as one unused binder `_h`. -/
@[hol "HOL/src/num/theories/arithmeticScript.sml" "MOD_MULT_MOD"]
theorem modMultMod (m n : Nat) (_h : 0 < n ∧ 0 < m) (x : Nat) :
    x % (n * m) % n = x % n :=
  Nat.mod_mul_right_mod x n m

/-- Original `DIV_MOD_MOD_DIV` (`arithmeticScript.sml`, re-exported through
`miscScript.sml`): dividing by `n` then reducing modulo `k` equals reducing
modulo `n * k` then dividing by `n`. -/
@[hol "HOL/src/num/theories/arithmeticScript.sml" "DIV_MOD_MOD_DIV"]
theorem divModModDiv (m n k : Nat) (h : 0 < n ∧ 0 < k) :
    m / n % k = m % (n * k) / n := by
  obtain ⟨hn, hk⟩ := h
  have hr : m % n < n := Nat.mod_lt _ hn
  have hs : m / n % k < k := Nat.mod_lt _ hk
  have hX : m % n + n * (m / n % k) < n * k := by nlinarith
  have hm : m = (m % n + n * (m / n % k)) + n * k * (m / n / k) := by
    have h1 := Nat.div_add_mod m n
    have h2 := Nat.div_add_mod (m / n) k
    nlinarith
  have hmod : ((m % n + n * (m / n % k)) + n * k * (m / n / k)) % (n * k)
      = m % n + n * (m / n % k) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hX]
  have hdiv : ((m % n + n * (m / n % k)) + n * k * (m / n / k)) / n
      = m / n % k + k * (m / n / k) := by
    have h3 : (m % n + n * (m / n % k)) + n * k * (m / n / k)
        = m % n + n * (m / n % k + k * (m / n / k)) := by ring
    rw [h3, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr, Nat.zero_add]
  rw [hm, hmod, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr, Nat.zero_add]

end Flapjack.Misc.DivModLemmas
