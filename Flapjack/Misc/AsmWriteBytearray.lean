module

public import Flapjack.HolRef
public import Flapjack.Misc.ListEl
public import Mathlib.Data.BitVec
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
Exact port of HOL `misc$asm_write_bytearray_def`
(`cakeml/misc/miscScript.sml:3758-3760`), used by the target semantics
`post_ffi_asm` successor state to write the bytes returned by the FFI call.

`asm_write_bytearray a [] m = m` and
`asm_write_bytearray a (x::xs) m = (a =+ x) (asm_write_bytearray (a+1w) xs m)`.

The recursion writes the tail first and then overwrites the head address, so an
earlier (head) byte overwrites a later one when the address wraps around; the
Lean renderer keeps that head-update-after-tail-recursion order, so the first
byte of the list wins at a wrapped address.

`'a word` is rendered as `BitVec width` with the reviewed `[NeZero width]`
discharge; `word8` is `BitVec 8`.
-/

namespace Flapjack

/-- Exact HOL `asm_write_bytearray_def` (`cakeml/misc/miscScript.sml:3758-3760`):
    `asm_write_bytearray a [] m = m` and
    `asm_write_bytearray a (x::xs) m = (a =+ x) (asm_write_bytearray (a+1w) xs m)`. -/
@[hol "cakeml/misc/miscScript.sml" "asm_write_bytearray_def" (words_as_type_indexed_bitvec)]
def asmWriteBytearrayHOL {width : Nat} [NeZero width] (address : BitVec width)
    (bytes : List (BitVec 8)) (memory : BitVec width → BitVec 8) : BitVec width → BitVec 8 :=
  match bytes with
  | [] => memory
  | x :: xs => fun k => if k = address then x else asmWriteBytearrayHOL (address + 1) xs memory k

/-- Original `mem_eq_imp_asm_write_bytearray_eq`: two memories that agree at
`k` stay equal at `k` after the same byte-array write. -/
@[hol "cakeml/misc/miscScript.sml" "mem_eq_imp_asm_write_bytearray_eq"
  (words_as_type_indexed_bitvec)]
theorem memEqImpAsmWriteBytearrayEq {width : Nat} [NeZero width]
    (a : BitVec width) (bs : List (BitVec 8)) (m1 : BitVec width → BitVec 8)
    (k : BitVec width) (m2 : BitVec width → BitVec 8) :
    m1 k = m2 k →
      asmWriteBytearrayHOL a bs m1 k = asmWriteBytearrayHOL a bs m2 k := by
  intro h
  induction bs generalizing a m1 m2 with
  | nil => exact h
  | cons x xs ih =>
      simp only [asmWriteBytearrayHOL]
      by_cases hk : k = a
      · simp only [if_pos hk]
      · simp only [if_neg hk]
        exact ih _ _ _ h

/-- Original `asm_write_bytearray_id`: if the memory already agrees with the
written bytes at every address the write touches, the write is the identity. -/
@[hol "cakeml/misc/miscScript.sml" "asm_write_bytearray_id"
  (words_as_type_indexed_bitvec)]
theorem asmWriteBytearrayId {width : Nat} [NeZero width] (a : BitVec width)
    (bs : List (BitVec 8)) (m : BitVec width → BitVec 8)
    (h : ∀ j, j < bs.length → m (a + BitVec.ofNat width j) = holEl j bs)
    (x : BitVec width) : asmWriteBytearrayHOL a bs m x = m x := by
  induction bs generalizing a with
  | nil => simp only [asmWriteBytearrayHOL]
  | cons b bs ih =>
      have h0 : m a = b := by
        have hh := h 0 (by simp)
        simpa [holEl, holHd] using hh
      simp only [asmWriteBytearrayHOL]
      by_cases hx : x = a
      · subst hx
        rw [if_pos rfl]
        exact h0.symm
      · simp only [if_neg hx]
        apply ih (a + 1) ?_
        intro j hj
        have hj' : j + 1 < (b :: bs).length := by simp [hj]
        have hh := h (j + 1) hj'
        rw [BitVec.ofNat_add] at hh
        simp only [holEl, List.tail_cons] at hh
        rw [← hh]
        ac_rfl

/-- Original `asm_write_bytearray_unchanged_alt`: an address outside the
written range keeps its old value. -/
@[hol "cakeml/misc/miscScript.sml" "asm_write_bytearray_unchanged_alt"
  (words_as_type_indexed_bitvec)]
theorem asmWriteBytearrayUnchangedAlt {width : Nat} [NeZero width] (a : BitVec width)
    (bs : List (BitVec 8)) (m : BitVec width → BitVec 8) (z : BitVec 8) (x : BitVec width)
    (h : z = m x) (hnotin : x ∉ {a + BitVec.ofNat width k | k < bs.length}) :
    asmWriteBytearrayHOL a bs m x = z := by
  induction bs generalizing a with
  | nil =>
      simp only [asmWriteBytearrayHOL]
      exact h.symm
  | cons b bs ih =>
      have hxa : x ≠ a := by
        intro he
        apply hnotin
        refine ⟨0, by simp, ?_⟩
        rw [he]
        simp
      have hnotin' : x ∉ {a + 1 + BitVec.ofNat width k | k < bs.length} := by
        rintro ⟨k, hk, he⟩
        apply hnotin
        refine ⟨k + 1, by simp [hk], ?_⟩
        rw [← he, BitVec.ofNat_add]
        ac_rfl
      simp only [asmWriteBytearrayHOL]
      rw [if_neg hxa]
      exact ih (a + 1) hnotin'

/-- Original `asm_write_bytearray_EL`: writing a byte list makes the address
`a + n2w x` hold the `x`-th byte, provided the write does not wrap. -/
@[hol "cakeml/misc/miscScript.sml" "asm_write_bytearray_EL"
  (words_as_type_indexed_bitvec)]
theorem asmWriteBytearrayEL {width : Nat} [NeZero width] (a : BitVec width)
    (bs : List (BitVec 8)) (m : BitVec width → BitVec 8) (x : Nat)
    (h : x < bs.length ∧ bs.length < 2 ^ width) :
    asmWriteBytearrayHOL a bs m (a + BitVec.ofNat width x) = holEl x bs := by
  induction bs generalizing a x with
  | nil => exact absurd h.1 (by simp)
  | cons b bs ih =>
      cases x with
      | zero =>
          simp only [asmWriteBytearrayHOL, holEl, holHd]
          simp
      | succ j =>
          obtain ⟨hx, hlen⟩ := h
          have hj : j < bs.length := by
            simp only [List.length_cons] at hx
            omega
          have hlen' : bs.length < 2 ^ width := by
            simp only [List.length_cons] at hlen
            omega
          have hlt : j + 1 < 2 ^ width := by
            simp only [List.length_cons] at hx
            omega
          have hne : a + BitVec.ofNat width (j + 1) ≠ a := by
            intro he
            have hz : BitVec.ofNat width (j + 1) = 0 := by
              have h2 := congrArg (fun t => t - a) he
              rw [add_sub_cancel_left, BitVec.sub_self] at h2
              exact h2
            have ht : (BitVec.ofNat width (j + 1)).toNat = 0 := by
              rw [hz]
              simp
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
            omega
          have heq : (a + 1) + BitVec.ofNat width j = a + BitVec.ofNat width (j + 1) := by
            rw [BitVec.ofNat_add]
            ac_rfl
          simp only [asmWriteBytearrayHOL, if_neg hne]
          rw [← heq]
          rw [ih (a + 1) j ⟨hj, hlen'⟩]
          simp only [holEl, List.tail_cons]

/-- Original `asm_write_bytearray_unchanged`: an address strictly before the
start or at/after the written range keeps its old value, provided the write
does not wrap. -/
@[hol "cakeml/misc/miscScript.sml" "asm_write_bytearray_unchanged"
  (words_as_type_indexed_bitvec)]
theorem asmWriteBytearrayUnchanged {width : Nat} [NeZero width] (a : BitVec width)
    (bs : List (BitVec 8)) (m : BitVec width → BitVec 8) (z : BitVec 8) (x : BitVec width)
    (h : (x < a ∨ a + BitVec.ofNat width bs.length ≤ x) ∧
      a.toNat + bs.length < 2 ^ width ∧ z = m x) :
    asmWriteBytearrayHOL a bs m x = z := by
  obtain ⟨hrange, hwrap, hz⟩ := h
  apply asmWriteBytearrayUnchangedAlt a bs m z x hz
  rintro ⟨k, hk, he⟩
  have hklt : k < 2 ^ width := by omega
  have hknw : a.toNat + k < 2 ^ width := by omega
  have hnat : (a + BitVec.ofNat width k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hknw]
  have hnatlen : (a + BitVec.ofNat width bs.length).toNat = a.toNat + bs.length := by
    have hlenlt : bs.length < 2 ^ width := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenlt, Nat.mod_eq_of_lt hwrap]
  rcases hrange with hlt | hle
  · rw [BitVec.lt_def] at hlt
    have hx : x.toNat = a.toNat + k := by
      rw [← he, hnat]
    omega
  · rw [BitVec.le_def] at hle
    have hx : x.toNat = a.toNat + k := by
      rw [← he, hnat]
    rw [hnatlen] at hle
    omega

end Flapjack
