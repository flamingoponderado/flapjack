module

public import Flapjack.Misc.BalancedMap.CompareSubmap
public import Flapjack.FiniteMap.Comparison.OrderTheorems

@[expose] public section

/-!
# Balanced-map comparison setup

Ports `compare_good_cmp` and the local lemmas `NONE_lem`, `pair_cmp_lem` and
`EXT2` from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:3232-3330`.
-/

namespace Flapjack.Misc.BalancedMap

open FiniteMap.Comparison
open Flapjack.Basis.Pure.MlList

/-- HOL `NONE_lem`: an optional value is `NONE` exactly when it is not `SOME`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "NONE_lem"]
theorem noneLem {α : Type} (x : Option α) :
    x = none ↔ ¬ ∃ y : α, x = some y := by
  cases x with
  | none => simp
  | some y => simp

/-- HOL `pair_cmp_lem`: the pair comparator is `Equal` exactly when both
component comparisons are `Equal`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "pair_cmp_lem"]
theorem pairCmpLem {α β γ δ : Type} (cmp1 : α → β → Ordering)
    (cmp2 : γ → δ → Ordering) (x1 : α) (x2 : γ) (y1 : β) (y2 : δ) :
    pairCmp cmp1 cmp2 (x1, x2) (y1, y2) = .eq ↔
      cmp1 x1 y1 = .eq ∧ cmp2 x2 y2 = .eq := by
  unfold pairCmp
  by_cases h : cmp1 x1 y1 = .eq
  · simp [h]
  · simp [h]

/-- HOL `EXT2`: two sets of pairs are equal exactly when they have the same
members at every key-value pair. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "EXT2"]
theorem ext2 {α β : Type} (s1 s2 : Set (α × β)) :
    s1 = s2 ↔ ∀ (k : α) (v : β), (k, v) ∈ s1 ↔ (k, v) ∈ s2 := by
  constructor
  · intro h k v
    rw [h]
  · intro h
    ext p
    obtain ⟨k, v⟩ := p
    exact h k v

/-- HOL `compare_good_cmp`: the map comparator formed from two good key and
value comparators is good.  Length note: HOL is 15 lines (3232-3246); Lean is
60 lines (about 4x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "compare_good_cmp"]
theorem compareGoodCmp {α β : Type} (cmp1 : α → α → Ordering)
    (cmp2 : β → β → Ordering) (h : goodCmp cmp1 ∧ goodCmp cmp2) :
    goodCmp (compare cmp1 cmp2) := by
  have hpair : goodCmp (pairCmp cmp1 cmp2) := pairCmpGood cmp1 cmp2 h
  have hlist : goodCmp (listCompare (pairCmp cmp1 cmp2)) :=
    listCmpGood (pairCmp cmp1 cmp2) hpair
  rcases hlist with ⟨hrefl, hsym, hswap, heqLt, hltEq, heqEq, hltLt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simpa only [compare] using hrefl (toAscList t)
  · intro t1 t2 h12
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .eq := by
      simpa only [compare] using h12
    simpa only [compare] using hsym (toAscList t1) (toAscList t2) h12'
  · intro t1 t2
    simpa only [compare] using hswap (toAscList t1) (toAscList t2)
  · intro t1 t2 t3 h
    obtain ⟨h12, h23⟩ := h
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .eq := by
      simpa only [compare] using h12
    have h23' : listCompare (pairCmp cmp1 cmp2) (toAscList t2)
        (toAscList t3) = .lt := by
      simpa only [compare] using h23
    simpa only [compare] using
      heqLt (toAscList t1) (toAscList t2) (toAscList t3) ⟨h12', h23'⟩
  · intro t1 t2 t3 h
    obtain ⟨h12, h23⟩ := h
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .lt := by
      simpa only [compare] using h12
    have h23' : listCompare (pairCmp cmp1 cmp2) (toAscList t2)
        (toAscList t3) = .eq := by
      simpa only [compare] using h23
    simpa only [compare] using
      hltEq (toAscList t1) (toAscList t2) (toAscList t3) ⟨h12', h23'⟩
  · intro t1 t2 t3 h
    obtain ⟨h12, h23⟩ := h
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .eq := by
      simpa only [compare] using h12
    have h23' : listCompare (pairCmp cmp1 cmp2) (toAscList t2)
        (toAscList t3) = .eq := by
      simpa only [compare] using h23
    simpa only [compare] using
      heqEq (toAscList t1) (toAscList t2) (toAscList t3) ⟨h12', h23'⟩
  · intro t1 t2 t3 h
    obtain ⟨h12, h23⟩ := h
    have h12' : listCompare (pairCmp cmp1 cmp2) (toAscList t1)
        (toAscList t2) = .lt := by
      simpa only [compare] using h12
    have h23' : listCompare (pairCmp cmp1 cmp2) (toAscList t2)
        (toAscList t3) = .lt := by
      simpa only [compare] using h23
    simpa only [compare] using
      hltLt (toAscList t1) (toAscList t2) (toAscList t3) ⟨h12', h23'⟩

end Flapjack.Misc.BalancedMap
