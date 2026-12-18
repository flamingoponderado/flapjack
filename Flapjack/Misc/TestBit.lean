module

public import Flapjack.Misc.Bit
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# HOL `bit` `BIT` and the misc `BIT_11` family

`BIT b n` (`bitScript.sml:47`) is bit `b` of `n`, rendered as `Nat.testBit`.
The Mathlib bitwise import lives here rather than in `Flapjack.Misc.Bit` so
that the `LOG2` users keep their simp set unchanged.
-/

namespace Flapjack

/-- HOL `BIT` (`bitScript.sml:47`): `BIT b n = (BITS b b n = 1)`, the bit `b`
of `n` (least significant bit is bit 0). -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "BIT_def"]
def holBit (b n : Nat) : Bool := n.testBit b

/-- Original `NOT_BIT_GT_TWOEXP`: a number below `2 ^ i` has no set bit `i`. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "NOT_BIT_GT_TWOEXP"]
theorem notBitGtTwoExp (i n : Nat) (bound : n < 2 ^ i) : holBit i n = false :=
  Nat.testBit_eq_false_of_lt bound

/-- HOL `BITV` (`bitScript.sml:44`): `BITV n b = BITS b b n`, bit `b` of `n` as
    the number zero or one. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "BITV_def"]
def holBitv (n b : Nat) : Nat := n / 2 ^ b % 2

/-- HOL `MOD_2EXP` (`bitScript.sml:24`): `n` modulo `2 ^ x`. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "MOD_2EXP_def"]
def holMod2exp (x n : Nat) : Nat := n % 2 ^ x

/-- HOL `DIV_2EXP` (`bitScript.sml:27`): `n` divided by `2 ^ x`. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "DIV_2EXP_def"]
def holDiv2exp (x n : Nat) : Nat := n / 2 ^ x

/-- HOL `TIMES_2EXP` (`bitScript.sml:30`): `n` scaled by `2 ^ x`. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "TIMES_2EXP_def"]
def holTimes2exp (x n : Nat) : Nat := n * 2 ^ x

/-- HOL `DIVMOD_2EXP` (`bitScript.sml:33`): the quotient and remainder of `n`
    by `2 ^ x`. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "DIVMOD_2EXP_def"]
def holDivmod2exp (x n : Nat) : Nat × Nat := (n / 2 ^ x, n % 2 ^ x)

/-- HOL `SBIT` (`bitScript.sml:37`): the single bit `2 ^ n`, or zero. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "SBIT_def"]
def holSbit (b : Bool) (n : Nat) : Nat := if b then 2 ^ n else 0

/-- HOL `BITS` (`bitScript.sml:41`): bits `l` through `h` of `n` as a number. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "BITS_def"]
def holBits (h l n : Nat) : Nat := holMod2exp (h + 1 - l) (holDiv2exp l n)

/-- HOL `BITWISE` (`bitScript.sml:65`): `BITWISE n op x y` combines the bits
    below `n` of `x` and `y` with `op`.  Distinct from bitstring's list
    `bitwise`. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "BITWISE_def"]
def holNumBitwise (n : Nat) (op : Bool → Bool → Bool) (x y : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => holNumBitwise k op x y + holSbit (op (holBit k x) (holBit k y)) k

/-- Original `BIT_11`: two bit functions agree exactly when the numbers do. -/
@[hol "cakeml/misc/miscScript.sml" "BIT_11"]
theorem holBit_fn_eq (n m : Nat) : (holBit n = holBit m) ↔ n = m := by
  constructor
  · intro h
    have hz := congrFun h (2 ^ n)
    simp only [holBit, Nat.testBit_two_pow_self, Nat.testBit_two_pow] at hz
    simpa using hz
  · intro h
    rw [h]

/-- Original `BIT_11_2`: agreement below `2 ^ max n m` is agreement. -/
@[hol "cakeml/misc/miscScript.sml" "BIT_11_2"]
theorem holBit_max_iff (n m : Nat) :
    (∀ z, z < 2 ^ max n m → (holBit n z = holBit m z)) ↔ n = m := by
  constructor
  · intro h
    by_cases hn : n < max n m
    · have hmax : max n m = m := by omega
      have hn' : n < m := by omega
      have hz : 2 ^ n < 2 ^ max n m := by
        rw [hmax]
        exact Nat.pow_lt_pow_right (by decide) hn'
      have hbit := h (2 ^ n) hz
      simp only [holBit, Nat.testBit_two_pow_self, Nat.testBit_two_pow] at hbit
      simpa using hbit
    · by_cases hm : m < max n m
      · have hmax : max n m = n := by omega
        have hm' : m < n := by omega
        have hz : 2 ^ m < 2 ^ max n m := by
          rw [hmax]
          exact Nat.pow_lt_pow_right (by decide) hm'
        have hbit := h (2 ^ m) hz
        simp only [holBit, Nat.testBit_two_pow_self, Nat.testBit_two_pow] at hbit
        simpa [eq_comm] using hbit
      · have h1 : n = max n m := le_antisymm (Nat.le_max_left n m) (Nat.le_of_not_lt hn)
        have h2 : m = max n m := le_antisymm (Nat.le_max_right n m) (Nat.le_of_not_lt hm)
        omega
  · intro h
    subst h
    intro z _
    rfl

/-- Original `C_BIT_11`: agreement up to the logarithm is agreement. -/
@[hol "cakeml/misc/miscScript.sml" "C_BIT_11"]
theorem holBit_log2_iff (n m : Nat) :
    (∀ z, z ≤ holLOG2 (max n m) → (holBit z n = holBit z m)) ↔ n = m := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i ≤ holLOG2 (max n m)
    · simpa only [holBit] using h i hi
    · have hi' : holLOG2 (max n m) < i := Nat.lt_of_not_le hi
      have hmax : max n m < 2 ^ i := by
        by_cases h0 : max n m = 0
        · rw [h0]
          exact Nat.two_pow_pos i
        · have hpos : 0 < max n m := Nat.pos_of_ne_zero h0
          rw [holLOG2_eq_log2 hpos] at hi'
          exact (Nat.log2_lt h0).mp (by omega)
      have hn : n < 2 ^ i := Nat.lt_of_le_of_lt (Nat.le_max_left n m) hmax
      have hm : m < 2 ^ i := Nat.lt_of_le_of_lt (Nat.le_max_right n m) hmax
      simp only [Nat.testBit_eq_false_of_lt hn, Nat.testBit_eq_false_of_lt hm]
  · rintro rfl
    intro z _
    rfl

end Flapjack
