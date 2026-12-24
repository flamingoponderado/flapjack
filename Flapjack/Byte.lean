module

public import Flapjack.HolRef

@[expose] public section

/-! Counterpart of the pinned HOL `src/n-bit/byteScript.sml` byte extraction
and serialization definitions. Arbitrary positive word dimensions and byte
counts are retained, including sub-byte dimensions and cyclic extraction. -/
namespace Flapjack.HolByte

@[hol "HOL/src/n-bit/byteScript.sml" "byte_index_def"
  (words_as_type_indexed_bitvec)]
def byteIndex {width : Nat} [NeZero width] (address : BitVec width)
    (bigEndian : Bool) : Nat :=
  let d := width / 8
  if bigEndian then 8 * ((d - 1) - address.toNat % d)
  else 8 * (address.toNat % d)

@[hol "HOL/src/n-bit/byteScript.sml" "get_byte_def"
  (words_as_type_indexed_bitvec)]
def getByte {width : Nat} [NeZero width] (address value : BitVec width)
    (bigEndian : Bool) : BitVec 8 :=
  (value >>> byteIndex address bigEndian).setWidth 8

@[hol "HOL/src/n-bit/byteScript.sml" "word_to_bytes_aux_def"
  (words_as_type_indexed_bitvec)]
def wordToBytesAux {width : Nat} [NeZero width] :
    Nat → BitVec width → Bool → List (BitVec 8)
  | 0, _, _ => []
  | n + 1, value, bigEndian =>
      wordToBytesAux n value bigEndian ++
        [getByte (BitVec.ofNat width n) value bigEndian]

@[hol "HOL/src/n-bit/byteScript.sml" "word_to_bytes_def"
  (words_as_type_indexed_bitvec)]
def wordToBytes {width : Nat} [NeZero width] (value : BitVec width)
    (bigEndian : Bool) : List (BitVec 8) :=
  wordToBytesAux (width / 8) value bigEndian

/-- `byte_index` is always a multiple of 8: it is `8 * k` for the byte slot
    `k`. Flapjack-only helper for `byte_index_LESS_IMP`. -/
private theorem byteIndexModEight {width : Nat} [NeZero width] (x : BitVec width)
    (be : Bool) : byteIndex x be % 8 = 0 := by
  cases be
  · unfold byteIndex
    simp only [Bool.false_eq_true, ite_false]
    omega
  · unfold byteIndex
    simp only [ite_true]
    omega

/-- `byte_index` is below the word width when the width is 32 or 64 bits: the
    byte slot is below `width / 8`, so `8 * slot < width`. Flapjack-only
    helper for `byte_index_LESS_IMP`. -/
private theorem byteIndexLtWidth {width : Nat} [NeZero width] (x : BitVec width)
    (be : Bool) (hdim : width = 32 ∨ width = 64) : byteIndex x be < width := by
  obtain hd | hd := hdim
  · subst hd
    have hm : x.toNat % 4 < 4 := Nat.mod_lt _ (by omega)
    cases be
    · unfold byteIndex
      simp only [Bool.false_eq_true, ite_false]
      omega
    · unfold byteIndex
      simp only [ite_true]
      omega
  · subst hd
    have hm : x.toNat % 8 < 8 := Nat.mod_lt _ (by omega)
    cases be
    · unfold byteIndex
      simp only [Bool.false_eq_true, ite_false]
      omega
    · unfold byteIndex
      simp only [ite_true]
      omega

/-- Original `byte_index_LESS_IMP` (`cakeml/misc/miscScript.sml`, a `[local]`
    theorem): for 32- or 64-bit words, if `a`'s byte index is strictly below
    `a'`'s and `i < 8`, then `a`'s byte index plus `i` stays below `a'`'s, and
    `a'`'s stays inside `a`'s window widened by a full word. HOL's conjunct
    premise is kept as one hypothesis in HOL's variable order `a`, `be`, `a'`,
    `i`; the conclusion keeps HOL's four-way conjunction. -/
@[hol "cakeml/misc/miscScript.sml" "byte_index_LESS_IMP"
  (words_as_type_indexed_bitvec)]
theorem byteIndexLessImp (width : Nat) [NeZero width] (a : BitVec width) (be : Bool)
    (a' : BitVec width) (i : Nat)
    (h : (width = 32 ∨ width = 64) ∧
      byteIndex a be < byteIndex a' be ∧ i < 8) :
    byteIndex a be + i < byteIndex a' be ∧
      byteIndex a be ≤ i + byteIndex a' be ∧
      byteIndex a be + 8 ≤ i + byteIndex a' be ∧
      i + byteIndex a' be < byteIndex a be + width := by
  obtain ⟨hdim, hlt, hi⟩ := h
  have hw8 : width % 8 = 0 := by
    obtain hd | hd := hdim
    · omega
    · omega
  have hb8 : byteIndex a be % 8 = 0 := byteIndexModEight a be
  have hb8' : byteIndex a' be % 8 = 0 := byteIndexModEight a' be
  have hbw : byteIndex a be < width := byteIndexLtWidth a be hdim
  have hbw' : byteIndex a' be < width := byteIndexLtWidth a' be hdim
  omega

end Flapjack.HolByte
