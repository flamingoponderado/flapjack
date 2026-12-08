module

public import Flapjack.Basis.Pure.MlString
public import Flapjack.Misc.Words.Formatting

@[expose] public section

/-!
# Hexadecimal digits and hexadecimal strings

Counterparts of `num_to_hex_digit_def`
(`cakeml/compiler/backend/jsonLangScript.sml`), `num_to_hex_def` and
`num_to_hex_mlstring_def` (`cakeml/compiler/backend/presLangScript.sml`) over
the reviewed `HolChar = BitVec 8` (HOL `char`) and `MlString = implode string`
carriers.
-/

namespace Flapjack.Compiler.Backend.PresLang.Hex

open Flapjack.Basis.Pure.MlString

/-- Original `num_to_hex_digit_def`: one hexadecimal digit as a character
list, empty outside the sixteen digit values. -/
@[hol "cakeml/compiler/backend/jsonLangScript.sml" "num_to_hex_digit_def"]
def numToHexDigit (n : Nat) : List HolChar :=
  if n < 10 then [BitVec.ofNat 8 (48 + n)]
  else if n < 16 then [BitVec.ofNat 8 (55 + n)]
  else []

/-- Original `num_to_hex_def`: the hexadecimal digits of a number, least
significant last, as a character list. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_to_hex_def"]
def numToHex (n : Nat) : List HolChar :=
  (if n < 16 then [] else numToHex (n / 16)) ++ numToHexDigit (n % 16)
termination_by n
decreasing_by
  omega

/-- Original `num_to_hex_mlstring_def`: the `0x`-prefixed hexadecimal string. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_to_hex_mlstring_def"]
def numToHexMlstring (n : Nat) : MlString :=
  .implode ([BitVec.ofNat 8 48, BitVec.ofNat 8 120] ++ numToHex n)

/-- Original `num_to_hex_digit_eq`: below sixteen, the digit converter agrees
with the standard `HEX` character. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_to_hex_digit_eq"]
theorem numToHexDigit_eq (i : Nat) (h : i < 16) : numToHexDigit i = [holHex i] := by
  by_cases h10 : i < 10
  · simp [numToHexDigit, holHex, h10]
  · have hhex : 55 + i = 65 + (i - 10) := by omega
    simp [numToHexDigit, holHex, h10, h, hhex]

/-- The hexadecimal digits of a number, most significant first, are the
standard least-significant-first conversion reversed. -/
theorem numToHex_eq_n2l (n : Nat) : numToHex n = ((holN2l 16 n).map holHex).reverse := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 16
    · have hmod : n % 16 = n := Nat.mod_eq_of_lt h
      have hd : numToHexDigit n = [holHex n] := numToHexDigit_eq n h
      rw [numToHex.eq_1, holN2l.eq_1]
      simp [h, hmod, hd]
    · have hlt : ¬ (16 < 2) := by omega
      have hmod : n % 16 < 16 := Nat.mod_lt n (by omega)
      have hd : numToHexDigit (n % 16) = [holHex (n % 16)] := numToHexDigit_eq _ hmod
      have hih : numToHex (n / 16) = ((holN2l 16 (n / 16)).map holHex).reverse :=
        ih (n / 16) (Nat.div_lt_self (by omega) (by omega))
      rw [numToHex.eq_1, holN2l.eq_1]
      simp [h, hlt, hd, hih]

/-- Original `num_to_hex_eq`: the hexadecimal rendering of a word equals the
standard `word_to_hex_string`. `w2n` is `BitVec.toNat` and
`word_to_hex_string` is the tagged `holWordToHexString`, both under the
positive-width word translation. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_to_hex_eq" 62
  (words_as_type_indexed_bitvec)]
theorem numToHex_eq {width : Nat} [NeZero width] (w : BitVec width) :
    numToHex w.toNat = holWordToHexString w := by
  rw [holWordToHexString, holW2s, holN2s, numToHex_eq_n2l]

/-- Original `printable_def` (`cakeml/compiler/backend/jsonLangScript.sml:32`):
a character is printable when its code is in `[32, 127)` and it is neither a
double quote nor a backslash. -/
@[hol "cakeml/compiler/backend/jsonLangScript.sml" "printable_def"]
def printable (c : HolChar) : Bool :=
  32 ≤ c.toNat && c.toNat < 127 && c ≠ BitVec.ofNat 8 34 && c ≠ BitVec.ofNat 8 92

/-- Original `n_rev_hex_digs` (`jsonLangScript.sml:42`): the reverse-order
hexadecimal digits of a number, least significant first. -/
@[hol "cakeml/compiler/backend/jsonLangScript.sml" "n_rev_hex_digs"]
def nRevHexDigs : Nat → Nat → List HolChar
  | 0, _ => []
  | n + 1, x => numToHexDigit (x % 16) ++ nRevHexDigs n (x / 16)

end Flapjack.Compiler.Backend.PresLang.Hex
