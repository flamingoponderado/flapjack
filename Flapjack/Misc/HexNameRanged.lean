module

import all Init.Data.Repr

public import Flapjack.Display
public import Flapjack.Pancake.PanLang.NameRangedToString

@[expose] public section

/-!
# Byte range of Cake's hexadecimal rendering

`natToCakeHex` (`Flapjack/Display.lean`) prints `0x` followed by the base-16
digits of the value, upper-cased by `cakeHexUpper`. Every produced character is
ASCII, so the rendering is byte-rangeable (`NameRanged`). This is
infrastructure for the `names_as_string` display witnesses, not a
cross-language correspondence.

`import all Init.Data.Repr` is required because `Nat.digitChar` and
`Nat.toDigitsCore` are defined there and their bodies are not exposed by
default in module mode; the proofs below unfold them.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang

private theorem digitChar_toNat_lt_256_of_lt_16 :
    ∀ (d : Nat), d < 16 → (Nat.digitChar d).toNat < 256
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | 7, _ => by decide
  | 8, _ => by decide
  | 9, _ => by decide
  | 10, _ => by decide
  | 11, _ => by decide
  | 12, _ => by decide
  | 13, _ => by decide
  | 14, _ => by decide
  | 15, _ => by decide
  | n + 16, h => by omega

private theorem toDigitsCore_toNat_lt_256_hex (fuel x : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, c.toNat < 256) :
    ∀ c ∈ Nat.toDigitsCore 16 fuel x acc, c.toNat < 256 := by
  induction fuel generalizing x acc with
  | zero => simpa [Nat.toDigitsCore.eq_1] using hacc
  | succ f ih =>
    rw [Nat.toDigitsCore.eq_2]
    split
    · intro c hc
      rcases List.mem_cons.mp hc with h | h
      · rw [h]
        exact digitChar_toNat_lt_256_of_lt_16 _ (Nat.mod_lt _ (by decide))
      · exact hacc c h
    · intro c hc
      refine ih (x / 16) ((x % 16).digitChar :: acc) ?_ c hc
      intro d hd
      rcases List.mem_cons.mp hd with h | h
      · rw [h]
        exact digitChar_toNat_lt_256_of_lt_16 _ (Nat.mod_lt _ (by decide))
      · exact hacc d h

/-- `cakeHexUpper` preserves byte rangeability: it only rewrites the lowercase
    hexadecimal digits to their uppercase ASCII forms. -/
theorem cakeHexUpper_nameRanged {c : Char} (h : c.toNat < 256) :
    (cakeHexUpper c).toNat < 256 := by
  unfold cakeHexUpper
  split <;> first | decide | exact h

/-- The base-16 digits of a natural number are byte-rangeable. -/
theorem natToDigits16_nameRanged (n : Nat) :
    ∀ c ∈ Nat.toDigits 16 n, c.toNat < 256 := by
  have h : Nat.toDigits 16 n = Nat.toDigitsCore 16 (n + 1) n [] := by
    simp [Nat.toDigits]
  rw [h]
  exact toDigitsCore_toNat_lt_256_hex (n + 1) n [] (by simp)

/-- Cake's hexadecimal rendering `natToCakeHex` is byte-rangeable. -/
theorem nameRanged_natToCakeHex (n : Nat) : NameRanged (natToCakeHex n) := by
  unfold NameRanged natToCakeHex
  simp only [String.toList_append, String.toList_ofList, List.mem_append, List.mem_map]
  intro c hc
  rcases hc with hc | ⟨d, hd, rfl⟩
  · exact (by decide : NameRanged "0x") c hc
  · exact cakeHexUpper_nameRanged (natToDigits16_nameRanged n d hd)

end Flapjack
