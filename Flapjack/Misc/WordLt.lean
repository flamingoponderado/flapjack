module

public import Flapjack.HolRef
public import Mathlib.Data.BitVec

@[expose] public section

/-!
# HOL word lemmas (`cakeml/misc/miscScript.sml:4140-4154`)

`word_lt_0w` and `word_sub_lt` are unsigned `'a word` comparison lemmas.
HOL's `<` and `≤` on words are the unsigned comparisons, rendered as
`BitVec`'s `toNat`-based `<` and `≤`.
-/

namespace Flapjack

/-- Original `word_lt_0w`: a nonzero numeral word is positive, provided it
    does not wrap. -/
@[hol "cakeml/misc/miscScript.sml" "word_lt_0w" (words_as_type_indexed_bitvec)]
theorem wordLt0w {width : Nat} [NeZero width] (n : Nat) (h : 2 * n < 2 ^ width) :
    ((0 : BitVec width) < BitVec.ofNat width n ↔ 0 < n) := by
  have hn : n < 2 ^ width := by omega
  have e : ((0 : BitVec width) < BitVec.ofNat width n) =
      ((0 : BitVec width).toNat < (BitVec.ofNat width n).toNat) := rfl
  rw [e]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Original `word_sub_lt`: subtracting a positive word from a larger positive
    word strictly decreases it. -/
@[hol "cakeml/misc/miscScript.sml" "word_sub_lt" (words_as_type_indexed_bitvec)]
theorem wordSubLt {width : Nat} [NeZero width] (n m : BitVec width)
    (h : (0 : BitVec width) < n ∧ (0 : BitVec width) < m ∧ n ≤ m) : m - n < m := by
  obtain ⟨h1, _h2, h3⟩ := h
  rw [BitVec.lt_def] at h1 ⊢
  rw [BitVec.le_def] at h3
  rw [BitVec.toNat_sub]
  simp at h1
  have hmod : (2 ^ width - n.toNat + m.toNat) % 2 ^ width = m.toNat - n.toNat := by
    have he : 2 ^ width - n.toNat + m.toNat = 2 ^ width + (m.toNat - n.toNat) := by omega
    rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  omega

end Flapjack
