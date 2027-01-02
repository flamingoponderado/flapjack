module

public import Flapjack.Misc.BalancedMap.Core
public import Flapjack.Misc.BalancedMap.LookupSemantics

@[expose] public section

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

/-- Full recursive membership/optional-lookup law, retaining independent query,
stored-key and payload types. No comparator law or tree invariant is assumed. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "member_eq_lookup"]
theorem memberEqLookup {ι κ ν : Type} (cmp : ι → κ → Ordering) (query : ι)
    (tree : Map κ ν) : member cmp query tree = (lookup cmp query tree).isSome := by
  induction tree with
  | tip => rfl
  | bin size key value left right ihLeft ihRight =>
    cases h : cmp query key <;> simp [member, lookup, h, ihLeft, ihRight]

/-- HOL `member_thm`: membership is a defined semantic binding under the
comparator and tree invariant. Only the reviewed `toFmap` observation is
qualified. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "member_thm"
  (fmap_as_finite_support_result_observations := [Flapjack.Misc.BalancedMap.toFmap])]
theorem memberThm {κ ν : Type} (cmp : κ → κ → Ordering) (key : κ) (tree : Map κ ν)
    (h : goodCmp cmp ∧ invariant cmp tree) :
    member cmp key tree = true ↔ keySet cmp key ∈ (toFmap cmp tree).domain := by
  obtain ⟨hgood, hinv⟩ := h
  rw [memberEqLookup, lookupThm cmp key tree ⟨hgood, hinv⟩]
  cases hv : (toFmap cmp tree).lookup (keySet cmp key) with
  | none => simp [HolFiniteMapExact.domain, hv]
  | some value => simp [HolFiniteMapExact.domain, hv]

end Flapjack.Misc.BalancedMap
