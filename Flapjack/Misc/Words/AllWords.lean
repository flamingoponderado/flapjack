module

public import Flapjack.HolRef
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.Abel

@[expose] public section

/-! `all_words` from `cakeml/misc/miscScript.sml`: the set of `n` consecutive
words starting at `base`. -/

namespace Flapjack.Misc.Words

/-- Original `all_words`: the empty set at size zero, and the base word inserted
into the set of the remaining `n` consecutive words, whose base is the successor
word. -/
@[hol "cakeml/misc/miscScript.sml" "all_words_def" (words_as_type_indexed_bitvec)]
def allWords {w : Nat} [NeZero w] (base : BitVec w) : Nat → Set (BitVec w)
  | 0 => ∅
  | n + 1 => Set.insert base (allWords (base + 1) n)

/-- Original `IN_all_words`: membership in the `n` consecutive words from
`base` is exactly being `base` plus a smaller index. -/
@[hol "cakeml/misc/miscScript.sml" "IN_all_words" (words_as_type_indexed_bitvec)]
theorem mem_allWords {w : Nat} [NeZero w] (x base : BitVec w) (n : Nat) :
    x ∈ allWords base n ↔ ∃ i, i < n ∧ x = base + BitVec.ofNat w i := by
  induction n generalizing base with
  | zero => simp [allWords]
  | succ k ih =>
    rw [allWords]
    have hins : x ∈ Set.insert base (allWords (base + 1) k) ↔
        (x = base ∨ x ∈ allWords (base + 1) k) := Set.mem_insert_iff
    rw [hins, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · refine ⟨i + 1, by omega, ?_⟩
        rw [BitVec.ofNat_add]
        ac_rfl
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | j
      · left
        simp
      · right
        refine ⟨j, by omega, ?_⟩
        rw [BitVec.ofNat_add]
        ac_rfl

end Flapjack.Misc.Words
