module

public import Flapjack.Misc.BasicFacts
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# `ALL_DISTINCT (FLAT l)`

HOL `cakeml/misc/miscScript.sml:2302 ALL_DISTINCT_FLAT`: the flattening of a list
of lists has no duplicates exactly when each sublist has no duplicates and no
element occurs in two sublists at different positions.  `ALL_DISTINCT` is
`List.Nodup`, `FLAT` is `List.flatten`, `LENGTH` is `List.length` and `EL` is
`List.getElem`; HOL's conjunction premise `i < j ∧ j < LENGTH l` stays one
hypothesis binder.

The proof goes through Mathlib's `List.nodup_flatten`, which splits the
statement into the per-sublist condition and `List.Pairwise List.Disjoint`, and
`List.pairwise_iff_getElem`, which turns the pairwise condition into the index
condition.  `List.nodup_flatten` lives in `Mathlib.Data.List.Nodup`, which is
not imported by `Flapjack.Misc.BasicFacts`; it is imported here so that the
widely used `BasicFacts` module keeps its import graph and simp set unchanged.
-/

namespace Flapjack

/-- Original `ALL_DISTINCT_FLAT`. -/
@[hol "cakeml/misc/miscScript.sml" "ALL_DISTINCT_FLAT"]
theorem allDistinctFlat {α : Type} (l : List (List α)) :
    l.flatten.Nodup ↔
      (∀ l0, l0 ∈ l → l0.Nodup) ∧
        ∀ (i j : Nat) (h : i < j ∧ j < l.length) (e : α),
          e ∈ l[i]'(Nat.lt_trans h.1 h.2) → e ∉ l[j]'h.2 := by
  rw [List.nodup_flatten]
  constructor
  · rintro ⟨hnd, hpw⟩
    refine ⟨hnd, ?_⟩
    intro i j h e hei
    exact (List.pairwise_iff_getElem.mp hpw i j (Nat.lt_trans h.1 h.2) h.2 h.1) hei
  · rintro ⟨hnd, hidx⟩
    refine ⟨hnd, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.disjoint_left]
    intro e hei
    exact hidx i j ⟨hij, hj⟩ e hei

end Flapjack
