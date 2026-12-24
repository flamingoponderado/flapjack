module

public import Flapjack.Misc.AsmWriteBytearray
public import Flapjack.Misc.Words.AllWords
public import Mathlib.Data.Set.Insert

@[expose] public section

/-!
# `asm_write_bytearray` leaves addresses outside `all_words` alone

HOL `cakeml/misc/miscScript.sml:3816 asm_write_bytearray_unchanged_all_words`:
a byte-array write at `a` changes only the addresses in `all_words a (LENGTH bs)`,
so a memory that already agrees with the written bytes at `x` is unchanged at
`x` when `x` lies outside that set.  `asm_write_bytearray` is
`asmWriteBytearrayHOL` and `all_words` is `allWords`; the statement is
polymorphic in the address width only, so it carries the word qualifier.
-/

namespace Flapjack

open Flapjack.Misc.Words

/-- Original `asm_write_bytearray_unchanged_all_words`. -/
@[hol "cakeml/misc/miscScript.sml" "asm_write_bytearray_unchanged_all_words"
  (words_as_type_indexed_bitvec)]
theorem asmWriteBytearrayUnchangedAllWords {width : Nat} [NeZero width]
    (a : BitVec width) (bs : List (BitVec 8)) (m : BitVec width → BitVec 8)
    (z : BitVec 8) (x : BitVec width) :
    ¬ x ∈ allWords a bs.length ∧ z = m x →
      asmWriteBytearrayHOL a bs m x = z := by
  intro h
  induction bs generalizing a with
  | nil =>
      obtain ⟨hnotin, hz⟩ := h
      simp only [asmWriteBytearrayHOL]
      exact hz.symm
  | cons b rest ih =>
      obtain ⟨hnotin, hz⟩ := h
      have hne : x ≠ a := by
        intro hx
        apply hnotin
        rw [List.length_cons, hx]
        simp only [allWords]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
      have hnotin' : ¬ x ∈ allWords (a + 1) rest.length := by
        intro hmem
        apply hnotin
        rw [List.length_cons]
        simp only [allWords]
        exact Set.mem_insert_iff.mpr (Or.inr hmem)
      simp only [asmWriteBytearrayHOL, ite_eq_right hne]
      exact ih (a + 1) ⟨hnotin', hz⟩

end Flapjack
