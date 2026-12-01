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
open Basis.Pure.MlString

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

/-- A hexadecimal digit character always decodes to a value below 16. -/
private theorem holUnhex_lt_sixteen (c : HolChar) : holUnhex c < 16 := by
  simp only [holUnhex]
  by_cases h1 : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · rw [if_pos h1]
    omega
  · rw [if_neg h1]
    by_cases h2 : 97 ≤ c.toNat ∧ c.toNat ≤ 102
    · rw [if_pos h2]
      omega
    · rw [if_neg h2]
      by_cases h3 : 65 ≤ c.toNat ∧ c.toNat ≤ 70
      · rw [if_pos h3]
        omega
      · rw [if_neg h3]
        omega

/-- A trailing zero digit does not change the numeral `l2n` decodes to. -/
private theorem holL2n_append_zero (b : Nat) (xs : List Nat) :
    holL2n b (xs ++ [0]) = holL2n b xs := by
  induction xs with
  | nil => simp [holL2n]
  | cons x xs ih => simp [holL2n, ih]

/-- Original `num_from_hex_string_length_2`: two hexadecimal digits decode to a
number below 256. -/
@[hol "cakeml/misc/miscScript.sml" "num_from_hex_string_length_2"]
theorem numFromHexString_length_2 (d1 d2 : HolChar) :
    holNumFromHexString [d1, d2] < 256 := by
  have h1 := holUnhex_lt_sixteen d1
  have h2 := holUnhex_lt_sixteen d2
  simp only [holNumFromHexString, holS2n]
  simp only [List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    List.nil_append, List.singleton_append]
  simp only [holL2n]
  omega

/-- Original `num_from_hex_string_leading_0`: a leading `#"0"` digit does not
change the decoded value. -/
@[hol "cakeml/misc/miscScript.sml" "num_from_hex_string_leading_0"]
theorem numFromHexString_leading_0 (ls : List HolChar) (_h : ls ≠ []) :
    holNumFromHexString ((48 : BitVec 8) :: ls) = holNumFromHexString ls := by
  have h0 : holUnhex (48 : BitVec 8) = 0 := by simp [holUnhex]
  simp only [holNumFromHexString, holS2n]
  rw [List.reverse_cons]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [h0, holL2n_append_zero]

end Flapjack
