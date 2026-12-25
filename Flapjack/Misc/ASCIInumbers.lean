module

public import Flapjack.Misc.Numposrep
public import Flapjack.Basis.Pure.MlString

@[expose] public section

/-! Counterpart of pinned HOL ASCIInumbersScript character formatting. -/
namespace Flapjack
open Basis.Pure.MlString

/-- Complete original digit-to-character conversion, including invalid digits. -/
@[hol "HOL/src/string/ASCIInumbersScript.sml" "HEX"]
def holHex (n : Nat) : HolChar :=
  if n < 10 then BitVec.ofNat 8 (48 + n)
  else if n < 16 then BitVec.ofNat 8 (65 + (n - 10))
  else BitVec.ofNat 8 0

/-- Complete original arbitrary-base character conversion. -/
@[hol "HOL/src/string/ASCIInumbersScript.sml" "n2s_def"]
def holN2s (b : Nat) (f : Nat → HolChar) (n : Nat) : List HolChar :=
  ((holN2l b n).map f).reverse

/-- Original decimal wrapper retains the zero numeral's single digit. -/
@[hol "HOL/src/string/ASCIInumbersScript.sml" "num_to_dec_string_def"]
def holNumToDecString : Nat → List HolChar := holN2s 10 holHex

/-- Exact HOL `num_to_hex_string_def`
    (`HOL/src/string/ASCIInumbersScript.sml`): `n2s 16 HEX`. -/
@[hol "HOL/src/string/ASCIInumbersScript.sml" "num_to_hex_string_def"]
def holNumToHexString : Nat → List HolChar := holN2s 16 holHex

/-- Exact HOL `s2n_def` (`HOL/src/string/ASCIInumbersScript.sml:16`): map
    every character through `f`, reverse, then fold least-significant first in
    the given base. -/
@[hol "HOL/src/string/ASCIInumbersScript.sml" "s2n_def"]
def holS2n (b : Nat) (f : HolChar → Nat) (s : List HolChar) : Nat :=
  holL2n b (s.reverse.map f)

/-- Exact HOL `UNHEX` (`HOL/src/string/ASCIInumbersScript.sml:45`): the value
    of a hexadecimal digit character, and zero for any other character. -/
@[hol "HOL/src/string/ASCIInumbersScript.sml" "UNHEX"]
def holUnhex (c : HolChar) : Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then n - 48
  else if 97 ≤ n ∧ n ≤ 102 then 10 + n - 97
  else if 65 ≤ n ∧ n ≤ 70 then 10 + n - 65
  else 0

/-- Exact HOL `num_from_dec_string_def`
    (`HOL/src/string/ASCIInumbersScript.sml:74`): `s2n 10 UNHEX`. -/
@[hol "HOL/src/string/ASCIInumbersScript.sml" "num_from_dec_string_def"]
def holNumFromDecString : List HolChar → Nat := holS2n 10 holUnhex

/-- Exact HOL `num_from_hex_string_def`
    (`HOL/src/string/ASCIInumbersScript.sml:76`): `s2n 16 UNHEX`. -/
@[hol "HOL/src/string/ASCIInumbersScript.sml" "num_from_hex_string_def"]
def holNumFromHexString : List HolChar → Nat := holS2n 16 holUnhex

/-- Membership in a character list is membership of its character codes. -/
theorem mem_map_toNat (c : HolChar) (l : List HolChar) :
    c ∈ l ↔ c.toNat ∈ l.map BitVec.toNat := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, List.map_cons, ih]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (h | h)
      · left
        exact BitVec.eq_of_toNat_eq h
      · right
        exact h

/-- Original `isHexDigit_alt` (`fromSexpScript.sml:195`): a hexadecimal digit is
    one of the characters of `"0123456789abcdefABCDEF"`.  HOL writes the
    character set as `set "..."`; Lean uses membership in the exploded string
    list, the rendering used elsewhere for string character sets. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "isHexDigit_alt"]
theorem isHexDigit_alt (c : HolChar) :
    holIsHexDigit c = true ↔
      c ∈ MlString.explode (ofString "0123456789abcdefABCDEF") := by
  have hlist : MlString.explode (ofString "0123456789abcdefABCDEF") =
      [BitVec.ofNat 8 48, BitVec.ofNat 8 49, BitVec.ofNat 8 50, BitVec.ofNat 8 51,
       BitVec.ofNat 8 52, BitVec.ofNat 8 53, BitVec.ofNat 8 54, BitVec.ofNat 8 55,
       BitVec.ofNat 8 56, BitVec.ofNat 8 57,
       BitVec.ofNat 8 97, BitVec.ofNat 8 98, BitVec.ofNat 8 99, BitVec.ofNat 8 100,
       BitVec.ofNat 8 101, BitVec.ofNat 8 102,
       BitVec.ofNat 8 65, BitVec.ofNat 8 66, BitVec.ofNat 8 67, BitVec.ofNat 8 68,
       BitVec.ofNat 8 69, BitVec.ofNat 8 70] := by decide
  rw [hlist, mem_map_toNat, holIsHexDigit]
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_ofNat]
  omega

/-- Original `UNHEX_lt16` (`fromSexpScript.sml:201`): the value of a hexadecimal
    digit is below 16. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "UNHEX_lt16"]
theorem unhex_lt16 (c : HolChar) : holIsHexDigit c = true → holUnhex c < 16 := by
  rw [holIsHexDigit, holUnhex]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · rw [ite_eq_left (by omega)]
    omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    omega

end Flapjack
