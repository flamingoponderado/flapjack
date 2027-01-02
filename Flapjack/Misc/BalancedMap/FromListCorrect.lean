module

public import Flapjack.Misc.BalancedMap.FromList
public import Flapjack.Misc.BalancedMap.InsertCorrect
public import Flapjack.FiniteMap.AlistExact.Union

@[expose] public section

/-!
# Balanced-map `fromList` correctness

Ports `fromList_thm` from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:3878-3888`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

/-- HOL `fromList_thm`: construction from an association list preserves the
invariant and builds the key-class association-list map.
Length note: HOL is 11 lines (3878-3888), Lean is 21 lines (about 1.9x,
under 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "fromList_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap, Flapjack.HolFiniteMapExact.alistToFmap])]
theorem fromListThm {κ ν : Type} (cmp : κ → κ → Ordering)
    (entries : List (κ × ν)) (hgood : goodCmp cmp) :
    invariant cmp (fromList cmp entries) ∧
      toFmap cmp (fromList cmp entries) =
        Flapjack.HolFiniteMapExact.alistToFmap
          (entries.map (fun p : κ × ν => (keySet cmp p.1, p.2))) := by
  classical
  induction entries with
  | nil =>
    rw [List.map_nil, HolFiniteMapExact.alistToFmap_nil]
    exact ⟨trivial, rfl⟩
  | cons entry rest ih =>
    obtain ⟨key, value⟩ := entry
    have hstep : fromList cmp ((key, value) :: rest) =
        insert cmp key value (fromList cmp rest) := by
      simp [fromList]
    have hins := insertThm cmp key value (fromList cmp rest) ⟨hgood, ih.1⟩
    refine ⟨?_, ?_⟩
    · rw [hstep]
      exact hins.1
    · rw [hstep, hins.2, List.map_cons, HolFiniteMapExact.alistToFmap_cons, ih.2]

end Flapjack.Misc.BalancedMap
