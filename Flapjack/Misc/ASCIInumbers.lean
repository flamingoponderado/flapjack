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

end Flapjack
