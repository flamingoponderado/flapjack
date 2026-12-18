module

public import Flapjack.Pancake.Semantics.LoopSem
public import Flapjack.Misc.Words.AllWords

@[expose] public section

/-!
# HOL `read_bytearray` interacts with `all_words` and with word wrap

Counterparts of `cakeml/misc/miscScript.sml`'s `read_bytearray_IMP_mem_SOME` and
`read_bytearray_no_wrap`, over the reviewed `readBytearrayGenericHOL` reader and
the reviewed `allWords` set of consecutive words.  HOL's `IS_SOME x` is the
boolean `Option.isSome`, rendered here as `(...).isSome = true`, and `w2n` /
`dimword (:'a)` are `BitVec.toNat` / `2 ^ width` under the type-indexed word
translation.
-/

namespace Flapjack
open Flapjack.Misc.Words

/-- Original `read_bytearray_IMP_mem_SOME`: every word the reader consults has a
defined byte. -/
@[hol "cakeml/misc/miscScript.sml" "read_bytearray_IMP_mem_SOME"
  (words_as_type_indexed_bitvec)]
theorem readBytearrayImpMemSome {width : Nat} [NeZero width] {α : Type}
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

/-- Original `read_bytearray_no_wrap`: if the reader succeeds, the no-wrap bound
holds for every byte it consults, and the start address is in range, then the
whole span `w2n ptr + len` stays below `dimword (:'a)`. -/
@[hol "cakeml/misc/miscScript.sml" "read_bytearray_no_wrap"
  (words_as_type_indexed_bitvec)]
theorem readBytearrayNoWrap {width : Nat} [NeZero width] {α : Type}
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
      have hpt : ptr.toNat < 2 ^ width - 1 := by
        apply hb ptr
        rw [hm]
        rfl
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
        have hbound : (ptr + 1).toNat < 2 ^ width := by
          rw [h1]
          omega
        have hstep := ih (ptr + 1) hs' hbound
        omega

end Flapjack
