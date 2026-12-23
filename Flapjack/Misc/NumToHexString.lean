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
  · rw [ite_eq_left h1]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : 97 ≤ c.toNat ∧ c.toNat ≤ 102
    · rw [ite_eq_left h2]
      omega
    · rw [ite_eq_right h2]
      by_cases h3 : 65 ≤ c.toNat ∧ c.toNat ≤ 70
      · rw [ite_eq_left h3]
        omega
      · rw [ite_eq_right h3]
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

/-- Original `num_from_hex_string_length_2_less_16`: a two-digit hexadecimal
string decodes below 16 only when the leading digit is `#"0"`. -/
@[hol "cakeml/misc/miscScript.sml" "num_from_hex_string_length_2_less_16"]
theorem numFromHexString_length_2_less_16 (h1 h2 : HolChar)
    (hx : holIsHexDigit h1 = true)
    (hlt : holNumFromHexString [h1, h2] < 16) : h1 = 48 := by
  have hval : holNumFromHexString [h1, h2]
      = holUnhex h2 % 16 + 16 * (holUnhex h1 % 16) := by
    simp [holNumFromHexString, holS2n, holL2n]
  rw [hval] at hlt
  have hm : holUnhex h1 % 16 = 0 := by omega
  have hn : h1.toNat = 48 := by
    by_cases hA : 48 ≤ h1.toNat ∧ h1.toNat ≤ 57
    · simp only [holUnhex, ite_eq_left hA] at hm
      rw [Nat.mod_eq_of_lt (by omega)] at hm
      omega
    · by_cases hB : 97 ≤ h1.toNat ∧ h1.toNat ≤ 102
      · simp only [holUnhex, ite_eq_right hA, ite_eq_left hB] at hm
        rw [Nat.mod_eq_of_lt (by omega)] at hm
        omega
      · by_cases hC : 65 ≤ h1.toNat ∧ h1.toNat ≤ 70
        · simp only [holUnhex, ite_eq_right hA, ite_eq_right hB, ite_eq_left hC] at hm
          rw [Nat.mod_eq_of_lt (by omega)] at hm
          omega
        · exfalso
          simp only [holIsHexDigit, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hx
          omega
  exact BitVec.eq_of_toNat_eq (by simpa using hn)

/-- Every digit `holN2l` produces is below its base. -/
private theorem holN2l_lt_base (b : Nat) (hb : 2 ≤ b) (n : Nat) :
    ∀ d ∈ holN2l b n, d < b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [holN2l]
    by_cases hsmall : n < b ∨ b < 2
    · rw [ite_eq_left hsmall]
      intro d hd
      simp only [List.mem_singleton] at hd
      subst hd
      exact Nat.mod_lt _ (by omega)
    · rw [ite_eq_right hsmall]
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Nat.mod_lt _ (by omega)
      · exact ih (n / b) (Nat.div_lt_self (by omega) (by omega)) d hd

/-- Hexadecimal rendering of a digit below the base decodes back to it. -/
private theorem holUnhex_holHex (d : Nat) (h : d < 16) : holUnhex (holHex d) = d := by
  have hto : ∀ k, k < 256 → (BitVec.ofNat 8 k).toNat = k := by
    intro k hk
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases h1 : d < 10
  · have hc : holHex d = BitVec.ofNat 8 (48 + d) := by simp [holHex, h1]
    have hn : (BitVec.ofNat 8 (48 + d)).toNat = 48 + d := hto _ (by omega)
    simp only [hc, holUnhex, hn]
    rw [ite_eq_left (by omega : 48 ≤ 48 + d ∧ 48 + d ≤ 57)]
    omega
  · have hc : holHex d = BitVec.ofNat 8 (65 + (d - 10)) := by simp [holHex, h1, h]
    have hn : (BitVec.ofNat 8 (65 + (d - 10))).toNat = 65 + (d - 10) := hto _ (by omega)
    have hlo : ¬ (48 ≤ 65 + (d - 10) ∧ 65 + (d - 10) ≤ 57) := by omega
    have hlo2 : ¬ (97 ≤ 65 + (d - 10) ∧ 65 + (d - 10) ≤ 102) := by omega
    have hhi : 65 ≤ 65 + (d - 10) ∧ 65 + (d - 10) ≤ 70 := by omega
    simp only [hc, holUnhex, hn, ite_eq_right hlo, ite_eq_right hlo2, ite_eq_left hhi]
    omega

/-- Mapping the hex render/decode pair over base-16 digits is the identity. -/
private theorem map_holUnhex_holHex (l : List Nat) (h : ∀ d ∈ l, d < 16) :
    l.map (holUnhex ∘ holHex) = l := by
  induction l with
  | nil => rfl
  | cons d rest ih =>
    have hd : d < 16 := h d (by simp)
    have hrest : ∀ x ∈ rest, x < 16 := fun x hx => h x (by simp [hx])
    simp only [List.map_cons, Function.comp_apply, holUnhex_holHex d hd, ih hrest]

/-- Rendering then decoding a numeral in base at least two is the identity.
    Shared with the decimal rendering (`mlint`), so it is public. -/
theorem holL2n_holN2l (b : Nat) (hb : 2 ≤ b) (n : Nat) :
    holL2n b (holN2l b n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [holN2l]
    by_cases hsmall : n < b ∨ b < 2
    · rw [ite_eq_left hsmall]
      simp only [holL2n]
      have hmod : n % b = n := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
    · rw [ite_eq_right hsmall]
      simp only [holL2n]
      have hlt : n / b < n := Nat.div_lt_self (by omega) (by omega)
      rw [ih (n / b) hlt]
      have hmod : n % b % b = n % b := Nat.mod_eq_of_lt (Nat.mod_lt n (by omega))
      rw [hmod]
      exact Nat.mod_add_div n b

/-- Original `num_from_hex_string_num_to_hex_string`: hexadecimal rendering and
decoding are inverse on numerals. -/
@[hol "cakeml/misc/miscScript.sml" "num_from_hex_string_num_to_hex_string"]
theorem numFromHexString_numToHexString (n : Nat) :
    holNumFromHexString (holNumToHexString n) = n := by
  have hmap : (holN2l 16 n).map (holUnhex ∘ holHex) = holN2l 16 n :=
    map_holUnhex_holHex _ (holN2l_lt_base 16 (by decide) n)
  simp only [holNumFromHexString, holNumToHexString, holN2s, holS2n,
    List.reverse_reverse, List.map_map]
  rw [hmap]
  exact holL2n_holN2l 16 (by decide) n

end Flapjack
