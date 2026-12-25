module

import all Init.Data.Repr
import all Init.Data.Int.Repr

public import Flapjack.Pancake.PanLang.Prog

@[expose] public section

/-!
# Byte range of printed numbers

HOL's `toString` produces `mlstring` payloads built from decimal digits and,
for `int`, a leading `-`; every such character is below 256, so the Lean
`String` rendering of a printed number is byte-rangeable (`NameRanged`). These
are infrastructure facts about Lean's own `toString`, not a cross-language
correspondence.

`import all Init.Data.Repr` is required because `Nat.digitChar` and
`Nat.toDigitsCore` are defined there and their bodies are not exposed by
default in module mode; the proofs below unfold them.
-/

namespace Flapjack.Pancake.PanLang

open Flapjack.Basis.Pure.MlString

private theorem digitChar_toNat_lt_256 : ∀ (d : Nat), d < 10 → (Nat.digitChar d).toNat < 256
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
  | n + 10, h => by omega

private theorem toDigitsCore_toNat_lt_256 (fuel x : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, c.toNat < 256) :
    ∀ c ∈ Nat.toDigitsCore 10 fuel x acc, c.toNat < 256 := by
  induction fuel generalizing x acc with
  | zero => simpa [Nat.toDigitsCore.eq_1] using hacc
  | succ f ih =>
    rw [Nat.toDigitsCore.eq_2]
    intro c hc
    dsimp only at hc
    by_cases hzero : x / 10 = 0
    · rw [ite_eq_left hzero] at hc
      rcases List.mem_cons.mp hc with h | h
      · rw [h]
        exact digitChar_toNat_lt_256 _ (Nat.mod_lt _ (by decide))
      · exact hacc c h
    · rw [ite_eq_right hzero] at hc
      refine ih (x / 10) ((x % 10).digitChar :: acc) ?_ c hc
      intro d hd
      rcases List.mem_cons.mp hd with h | h
      · rw [h]
        exact digitChar_toNat_lt_256 _ (Nat.mod_lt _ (by decide))
      · exact hacc d h

/-- Decimal output of `toString` on a `Nat` is byte-rangeable. -/
theorem nameRanged_toString (n : Nat) : NameRanged (toString n) := by
  unfold NameRanged
  have h : (toString n).toList = Nat.toDigitsCore 10 (n + 1) n [] := by
    simp [Nat.toDigits, Nat.repr, String.toList_ofList]
  rw [h]
  exact toDigitsCore_toNat_lt_256 (n + 1) n [] (by simp)

/-- Concatenation of byte-rangeable strings is byte-rangeable. -/
theorem nameRanged_append {a b : String} (ha : NameRanged a) (hb : NameRanged b) :
    NameRanged (a ++ b) := by
  unfold NameRanged at *
  rw [String.toList_append]
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

/-- Signed decimal output of `toString` on an `Int` is byte-rangeable: HOL's
    `int` printer is a `-` sign followed by the decimal digits. -/
theorem nameRanged_toString_int (i : Int) : NameRanged (toString i) := by
  cases i with
  | ofNat n => simpa [Int.repr] using nameRanged_toString n
  | negSucc n =>
    refine nameRanged_append (by decide : NameRanged "-") ?_
    simpa [Int.repr] using nameRanged_toString n.succ

/-- Intercalating a byte-rangeable separator between byte-rangeable strings is
    byte-rangeable. -/
theorem nameRanged_intercalate (sep : String) (hsep : NameRanged sep) :
    ∀ xs : List String, (∀ x ∈ xs, NameRanged x) →
      NameRanged (String.intercalate sep xs) := by
  intro xs
  induction xs with
  | nil =>
    intro _
    simp only [String.intercalate_nil]
    decide
  | cons x xs ih =>
    intro hx
    cases xs with
    | nil =>
      simpa only [String.intercalate_singleton] using hx x (by simp)
    | cons y ys =>
      rw [String.intercalate_cons_cons]
      exact nameRanged_append
        (nameRanged_append (hx x (by simp)) hsep)
        (ih (fun z hz => hx z (by simp [hz])))

end Flapjack.Pancake.PanLang
