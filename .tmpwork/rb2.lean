import Flapjack.Pancake.Semantics.LoopSem
import Flapjack.Misc.Words.AllWords
import Mathlib.Data.BitVec
open Flapjack.Misc.Words

namespace Flapjack

theorem readBytearrayNoWrap_test {width : Nat} [NeZero width] {α : Type}
    (ptr : BitVec width) (len : Nat) (m : BitVec width → Option α)
    (h : (readBytearrayGenericHOL ptr len m).isSome = true ∧
      (∀ x, (m x).isSome = true → x.toNat < 2 ^ width - 1) ∧ ptr.toNat < 2 ^ width) :
    ptr.toNat + len < 2 ^ width := by
  obtain ⟨hs, hb, hp⟩ := h
  revert hs hp
  induction len generalizing ptr with
  | zero =>
    intro hs hp
    omega
  | succ j ih =>
    intro hs hp
    cases hm : m ptr with
    | none =>
      simp only [readBytearrayGenericHOL, hm] at hs
      simp at hs
    | some b =>
      have hpt : ptr.toNat < 2 ^ width - 1 := hb ptr (by rw [hm]; rfl)
      cases hr : readBytearrayGenericHOL (ptr + 1) j m with
      | none =>
        simp only [readBytearrayGenericHOL, hm, hr] at hs
        simp at hs
      | some bs =>
        have hs' : (readBytearrayGenericHOL (ptr + 1) j m).isSome = true := by
          rw [hr]
          rfl
        have h1 : (ptr + 1).toNat = ptr.toNat + 1 := by
          rw [BitVec.toNat_add]
          have hw : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
          have h1' : BitVec.toNat (1 : BitVec width) = 1 := by simp [hw]
          rw [h1', Nat.mod_eq_of_lt (by omega)]
        have hstep := ih (ptr + 1) hs' (by rw [h1]; omega)
        omega

end Flapjack
