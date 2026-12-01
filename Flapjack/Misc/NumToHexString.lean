module

public import Flapjack.Misc.ASCIInumbers

@[expose] public section

/-!
# Hex rendering lengths

Counterparts of `cakeml/misc/miscScript.sml`'s `num_to_hex_string_length_1`
and `num_to_hex_string_length_2`: the hexadecimal rendering of a number below
16 has one character, and of a number from 16 to 255 has two.
-/

namespace Flapjack

/-- `n2l` in base 16 stops at a single digit once the number is below 16. -/
private theorem holN2l_sixteen_single {n : Nat} (h : n < 16) :
    holN2l 16 n = [n % 16] := by
  rw [holN2l]
  simp [h]

/-- Original `num_to_hex_string_length_1`: a number below 16 renders as one
hexadecimal digit. -/
@[hol "cakeml/misc/miscScript.sml" "num_to_hex_string_length_1"]
theorem numToHexString_length_1 (x : Nat) (h : x < 16) :
    (holNumToHexString x).length = 1 := by
  have hx := holN2l_sixteen_single h
  simp [holNumToHexString, holN2s, hx, Nat.mod_eq_of_lt h]

/-- Original `num_to_hex_string_length_2`: a number from 16 to 255 renders as
two hexadecimal digits. -/
@[hol "cakeml/misc/miscScript.sml" "num_to_hex_string_length_2"]
theorem numToHexString_length_2 (x : Nat) (h : 16 ≤ x ∧ x < 256) :
    (holNumToHexString x).length = 2 := by
  obtain ⟨h1, h2⟩ := h
  have hdiv : x / 16 < 16 := by omega
  have hstep : holN2l 16 x = x % 16 :: holN2l 16 (x / 16) := by
    rw [holN2l]
    simp [Nat.not_lt.mpr h1]
  have hbase := holN2l_sixteen_single hdiv
  simp [holNumToHexString, holN2s, hstep, hbase]

end Flapjack
