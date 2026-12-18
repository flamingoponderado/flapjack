module

public import Flapjack.Misc.Sptree.MapiLookup
public import Flapjack.Misc.Sptree.MapiWf
public import Flapjack.Misc.Sptree.FromList.Laws

@[expose] public section

/-!
The indexed map of a sequentially constructed tree, counterpart of
`mapi_fromList` in `hol4/src/finite_maps/sptreeScript.sml`.
-/
namespace Flapjack

/-- Exact HOL `mapi_fromList` (`sptreeScript.sml:2152-2153`): mapping the
    sequential construction pointwise equals constructing the mapped list.
    HOL proves it by tree extensionality (`spt_eq_thm`) with `wf_mapi`,
    `wf_fromList` and the lookup equations; the port does the same through the
    tagged renderings, with `List.getElem_mapIdx` closing the list side. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "mapi_fromList"]
theorem sptMapiFromList {α β : Type} (f : Nat → α → β) (ls : List α) :
    sptMapi f (sptFromList ls) = sptFromList (ls.mapIdx f) := by
  rw [sptEqThm _ _ ⟨sptWfMapi f (sptFromList ls), sptWfFromList (ls.mapIdx f)⟩]
  intro key
  rw [sptLookupMapi, sptLookupFromList, sptLookupFromList]
  split
  all_goals simp_all [List.getElem_mapIdx]

end Flapjack
