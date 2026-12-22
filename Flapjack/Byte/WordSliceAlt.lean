module

public import Flapjack.Byte
public import Flapjack.Misc.Alignment

@[expose] public section

namespace Flapjack.HolByte

/-- Literal HOL FCP slice: retain exactly those bits whose indices lie in the
half-open interval [low, high). Arbitrary bounds, including inverted intervals
and bounds above the word dimension, are part of the original definition. -/
@[hol "HOL/src/n-bit/byteScript.sml" "word_slice_alt_def"
  (words_as_type_indexed_bitvec)]
def wordSliceAlt {width : Nat} [NeZero width] (high low : Nat)
    (word : BitVec width) : BitVec width :=
  (BitVec.ofBoolListLE (List.ofFn (fun index : Fin width =>
    decide (low ≤ index.val ∧ index.val < high) && word.getLsbD index.val))).cast
      (by simp)

/-- Flapjack infrastructure exposing the original FCP equation at every
in-range bit, without hypotheses on the two slice bounds. -/
theorem wordSliceAlt_bit {width : Nat} [NeZero width] (high low : Nat)
    (word : BitVec width) (index : Fin width) :
    (wordSliceAlt high low word).getLsbD index.val =
      (decide (low ≤ index.val ∧ index.val < high) && word.getLsbD index.val) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun i : Fin width =>
    decide (low ≤ i.val ∧ i.val < high) && word.getLsbD i.val))).getLsbD index.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD]

/-- Original `word_slice_alt_zero` (`byteScript.sml:927`):
`word_slice_alt h l 0w = 0w`. -/
@[hol "HOL/src/n-bit/byteScript.sml" "word_slice_alt_zero" 927
  (words_as_type_indexed_bitvec)]
theorem wordSliceAlt_zero {width : Nat} [NeZero width] (h l : Nat) :
    wordSliceAlt h l (0 : BitVec width) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordSliceAlt_bit h l (0 : BitVec width) ⟨i, hi⟩]
  simp

/-- Original `word_slice_alt_empty` (`byteScript.sml:933`):
`h ≤ l ⇒ word_slice_alt h l w = 0w`. -/
@[hol "HOL/src/n-bit/byteScript.sml" "word_slice_alt_empty" 933
  (words_as_type_indexed_bitvec)]
theorem wordSliceAlt_empty {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) (hh : h ≤ l) :
    wordSliceAlt h l w = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordSliceAlt_bit h l w ⟨i, hi⟩]
  have hnot : ¬ (l ≤ i ∧ i < h) := by omega
  simp [hnot]

/-- Original `word_slice_alt_full` (`byteScript.sml:942`):
`dimindex (:α) ≤ h ⇒ word_slice_alt h 0 w = w`. -/
@[hol "HOL/src/n-bit/byteScript.sml" "word_slice_alt_full" 942
  (words_as_type_indexed_bitvec)]
theorem wordSliceAlt_full {width : Nat} [NeZero width] (h : Nat)
    (w : BitVec width) (hh : width ≤ h) :
    wordSliceAlt h 0 w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordSliceAlt_bit h 0 w ⟨i, hi⟩]
  have hlt : i < h := by omega
  simp [hlt]

/-- Original `word_slice_alt_word_slice` (`byteScript.sml:510`):
`h ≤ dimindex (:α) ⇒ word_slice_alt (SUC h) l w = word_slice h l w`. -/
-- Proof length: HOL 4 lines; Lean 12 proof lines + 4 helper lines (about 4x).
@[hol "HOL/src/n-bit/byteScript.sml" "word_slice_alt_word_slice" 510
  (words_as_type_indexed_bitvec)]
theorem wordSliceAlt_wordSlice {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) (_hh : h ≤ width) :
    wordSliceAlt (h + 1) l w = holWordSlice h l w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordSliceAlt_bit (h + 1) l w ⟨i, hi⟩]
  simp only [holWordSlice, getLsbD_holFcpWord]
  have hcond : l ≤ i ∧ i < h + 1 ↔ l ≤ i ∧ i ≤ min h (width - 1) := by
    constructor
    · rintro ⟨hl, hs⟩
      exact ⟨hl, Nat.le_min.mpr ⟨by omega, by omega⟩⟩
    · rintro ⟨hl, hs⟩
      have hle := (Nat.le_min.mp hs).1
      exact ⟨hl, by omega⟩
  simp [hi, hcond]

/-- Original `word_slice_shift` (`byteScript.sml:520`):
`h < dimindex (:α) ⇒ (h '' l) w = w >>> l << l << (dimindex - SUC h) >>> (dimindex - SUC h)`. -/
-- Proof length: HOL 9 lines; Lean 19 proof lines (about 2.1x).
@[hol "HOL/src/n-bit/byteScript.sml" "word_slice_shift" 520
  (words_as_type_indexed_bitvec)]
theorem wordSliceShift {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) (hh : h < width) :
    holWordSlice h l w =
      (((w >>> l) <<< l) <<< (width - (h + 1))) >>> (width - (h + 1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordSlice, getLsbD_holFcpWord,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hl : l ≤ i
  · by_cases hs : i ≤ h
    · have hk1 : width - (h + 1) + i < width := by omega
      have hk2 : ¬ width - (h + 1) + i < width - (h + 1) := by omega
      have hli : ¬ i < l := by omega
      have hmin : i ≤ min h (width - 1) := by
        exact Nat.le_min.mpr ⟨hs, by omega⟩
      simp [hi, hl, hk1, hk2, hli, hmin]
    · have hk : ¬ width - (h + 1) + i < width := by omega
      have hmin : ¬ i ≤ min h (width - 1) := by
        intro hle
        exact hs (Nat.le_trans (Nat.le_min.mp hle).1 (by omega))
      simp [hi, hl, hk, hmin]
  · have hli : i < l := by omega
    simp [hi, hl, hli]

/-- Original `word_slice_alt_shift` (`byteScript.sml:535`):
`h ≤ dimindex (:α) ⇒ word_slice_alt h l w = w >>> l << l << (dimindex - h) >>> (dimindex - h)`. -/
@[hol "HOL/src/n-bit/byteScript.sml" "word_slice_alt_shift" 535
  (words_as_type_indexed_bitvec)]
theorem wordSliceAlt_shift {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) (hh : h ≤ width) :
    wordSliceAlt h l w = (((w >>> l) <<< l) <<< (width - h)) >>> (width - h) := by
  cases h with
  | zero =>
      have hempty : wordSliceAlt 0 l w = 0 := wordSliceAlt_empty 0 l w (Nat.zero_le l)
      rw [hempty]
      simp
  | succ m =>
      have hm : m < width := by omega
      rw [wordSliceAlt_wordSlice m l w (Nat.le_of_lt hm)]
      exact wordSliceShift m l w hm

end Flapjack.HolByte
