import Flapjack.Misc.AsmWriteBytearray
import Flapjack.Misc.ListEl
import Mathlib.Data.BitVec
import Mathlib.Tactic.Abel
open Flapjack

namespace Flapjack

theorem asmWriteBytearrayAppend_test {width : Nat} [NeZero width] (a : BitVec width)
    (l1 l2 : List (BitVec 8)) (m : BitVec width → BitVec 8)
    (h : a.toNat + l1.length + l2.length < 2 ^ width) :
    asmWriteBytearrayHOL a (l1 ++ l2) m =
      asmWriteBytearrayHOL (a + BitVec.ofNat width l1.length) l2
        (asmWriteBytearrayHOL a l1 m) := by
  induction l1 generalizing a with
  | nil => simp [asmWriteBytearrayHOL]
  | cons b l1 ih =>
      simp only [List.length_cons] at h
      funext k
      by_cases hk : k = a
      · rw [hk]
        have hlt : l1.length + 1 < 2 ^ width := by omega
        have hnw : a.toNat + (l1.length + 1) < 2 ^ width := by omega
        have ha' : a < a + BitVec.ofNat width (l1.length + 1) := by
          rw [BitVec.lt_def]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hnw]
          omega
        have hwrap' : (a + BitVec.ofNat width (l1.length + 1)).toNat + l2.length < 2 ^ width := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hnw]
          omega
        have hinner : b = asmWriteBytearrayHOL a (b :: l1) m a := by
          simp [asmWriteBytearrayHOL]
        have hL : asmWriteBytearrayHOL a ((b :: l1) ++ l2) m a = b := by
          simp [asmWriteBytearrayHOL, List.cons_append]
        rw [hL]
        exact (asmWriteBytearrayUnchanged (a + BitVec.ofNat width (l1.length + 1)) l2
          (asmWriteBytearrayHOL a (b :: l1) m) b a ⟨Or.inl ha', hwrap', hinner⟩).symm
      · have hstep : a + BitVec.ofNat width (l1.length + 1) =
            (a + 1) + BitVec.ofNat width l1.length := by
          rw [BitVec.ofNat_add]
          ac_rfl
        have hb : (a + 1).toNat + l1.length + l2.length < 2 ^ width := by
          have h1 : (a + 1).toNat = a.toNat + 1 := by
            rw [BitVec.toNat_add]
            have hw : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
            have h1' : BitVec.toNat (1 : BitVec width) = 1 := by simp [hw]
            rw [h1', Nat.mod_eq_of_lt (by omega : a.toNat + 1 < 2 ^ width)]
          omega
        have hih : asmWriteBytearrayHOL (a + 1) (l1 ++ l2) m =
            asmWriteBytearrayHOL ((a + 1) + BitVec.ofNat width l1.length) l2
              (asmWriteBytearrayHOL (a + 1) l1 m) :=
          ih (a + 1) hb
        have hinnerEq : asmWriteBytearrayHOL a (b :: l1) m k =
            asmWriteBytearrayHOL (a + 1) l1 m k := by
          simp only [asmWriteBytearrayHOL]
          rw [if_neg hk]
        have hL : asmWriteBytearrayHOL a ((b :: l1) ++ l2) m k =
            asmWriteBytearrayHOL (a + 1) (l1 ++ l2) m k := by
          simp only [asmWriteBytearrayHOL, List.cons_append]
          rw [if_neg hk]
        rw [hL]
        simp only [List.length_cons]
        rw [hstep]
        rw [memEqImpAsmWriteBytearrayEq ((a + 1) + BitVec.ofNat width l1.length) l2
          (asmWriteBytearrayHOL a (b :: l1) m) k (asmWriteBytearrayHOL (a + 1) l1 m) hinnerEq]
        rw [← hih]

end Flapjack
