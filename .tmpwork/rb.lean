import Flapjack.Pancake.Semantics.LoopSem
import Flapjack.Misc.Words.AllWords
import Mathlib.Data.BitVec
open Flapjack.Misc.Words

namespace Flapjack

theorem readBytearrayImpMemSome_test {width : Nat} [NeZero width] {α : Type}
    (p : BitVec width) (n : Nat) (m : BitVec width → Option α) (ba : List α)
    (h : readBytearrayGenericHOL p n m = some ba) :
    ∀ k, k ∈ allWords p n → (m k).isSome = true := by
  revert ba
  induction n generalizing p with
  | zero =>
    intro ba h k hk
    simp [allWords] at hk
  | succ j ih =>
    intro ba h k hk
    simp only [allWords] at hk
    cases hb : m p with
    | none =>
      simp only [readBytearrayGenericHOL, hb] at h
      simp at h
    | some b =>
      simp only [readBytearrayGenericHOL, hb] at h
      cases hr : readBytearrayGenericHOL (p + 1) j m with
      | none =>
        simp only [hr] at h
        simp at h
      | some bs =>
        rcases hk with rfl | hk
        · rw [hb]
          rfl
        · exact ih (p + 1) bs hr k hk

end Flapjack

namespace Flapjack

theorem readBytearrayNoWrap_test {width : Nat} [NeZero width] {α : Type}
    (ptr : BitVec width) (len : Nat) (m : BitVec width → Option α)
    (h : (readBytearrayGenericHOL ptr len m).isSome = true ∧
      (∀ x, (m x).isSome = true → x.toNat < 2 ^ width - 1) ∧ ptr.toNat < 2 ^ width) :
    ptr.toNat + len < 2 ^ width := by
  obtain ⟨hs, hb, hp⟩ := h
  induction len generalizing ptr with
  | zero => omega
  | succ j ih =>
    cases hm : m ptr with
    | none =>
      simp only [readBytearrayGenericHOL, hm] at hs
      simp at hs
    | some b =>
      simp only [readBytearrayGenericHOL, hm] at hs
      simp at hs
      have hpt : ptr.toNat < 2 ^ width - 1 := hb ptr (by rw [hm]; rfl)
      have h1 : (ptr + 1).toNat = ptr.toNat + 1 := by
        rw [BitVec.toNat_add]
        have hw : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
        have h1' : BitVec.toNat (1 : BitVec width) = 1 := by simp [hw]
        rw [h1', Nat.mod_eq_of_lt (by omega)]
      have := ih (ptr + 1) ⟨hs, hb, by rw [h1]; omega⟩
      omega

end Flapjack
