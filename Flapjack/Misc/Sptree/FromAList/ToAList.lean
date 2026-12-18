module

public import Flapjack.Misc.Sptree.FromAList.Lookup
public import Flapjack.Misc.Sptree.ToAListMem

@[expose] public section

/-!
Round trips between the association-list and sparse-tree carriers of
`hol4/src/finite_maps/sptreeScript.sml`.
-/
namespace Flapjack

/-- Exact HOL `lookup_fromAList_toAList` (`sptreeScript.sml:1501-1505`): lookup
    in the association-list image of a tree agrees with the tree's own lookup.
    HOL rewrites with `lookup_fromAList` and `ALOOKUP_toAList`; the port uses
    the same two tagged renderings. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "lookup_fromAList_toAList"]
theorem sptLookupFromAListToAList {α : Type} (t : Spt α) (x : Nat) :
    sptLookup x (sptFromAList (sptToAList t)) = sptLookup x t := by
  rw [sptLookupFromAList, alookup_sptToAList]

end Flapjack
