module

public import Flapjack.Misc.Sptree.FromAList.Lookup
public import Flapjack.Misc.Sptree.ToAList
public import Flapjack.Misc.Sorting
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# `toAList (fromAList p)` is a permutation of `p`

Port of `backendProofScript.sml:2773` `PERM_toAList_fromAList`. HOL proves it by
`PERM_ALL_DISTINCT` (`HOL/src/sort/sortingScript.sml:1004`): both lists are
`ALL_DISTINCT` (the rebuilt tree's keys by `ALL_DISTINCT_MAP_FST_toAList`, the
input by hypothesis) and have the same members, which `MEM_toAList`,
`lookup_fromAList` and `MEM_ALOOKUP` establish.  The Lean proof reads the same
obligations through `holPerm` (HOL's `PERM`), `List.perm_iff_count` and the
tagged sptree/alist membership lemmas.  No distinct-value or well-formedness
premise is added.
-/

namespace Flapjack

/-- Original `PERM_toAList_fromAList` (`backendProofScript.sml:2773`): with
    distinct keys, rebuilding a sparse tree from an association list and
    enumerating it again returns a permutation of the original list. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "PERM_toAList_fromAList" 2773]
theorem holPermToAListFromAList {α : Type} (p : List (Nat × α))
    (hd : (p.map Prod.fst).Nodup) :
    holPerm (sptToAList (sptFromAList p)) p := by
  classical
  have hndTree : (sptToAList (sptFromAList p)).Nodup :=
    List.Nodup.of_map Prod.fst (sptAllDistinctMapFstToAList (sptFromAList p))
  have hndList : p.Nodup := List.Nodup.of_map Prod.fst hd
  have hmem : ∀ x : Nat × α, x ∈ sptToAList (sptFromAList p) ↔ x ∈ p := by
    intro x
    obtain ⟨k, v⟩ := x
    rw [sptMemToAList, sptLookupFromAList]
    exact ⟨fun h => holALookup_member p k v h,
      fun h => holALookup_of_distinct_member p k v ⟨hd, h⟩⟩
  rw [holPerm_iff, List.perm_iff_count]
  intro x
  by_cases hx : x ∈ p
  · rw [List.count_eq_one_of_mem hndTree ((hmem x).mpr hx),
      List.count_eq_one_of_mem hndList hx]
  · have htree : (sptToAList (sptFromAList p)).count x = 0 := by
      rw [List.count_eq_zero]
      exact fun h => hx ((hmem x).mp h)
    have hlist : p.count x = 0 := by
      rw [List.count_eq_zero]
      exact hx
    rw [htree, hlist]

end Flapjack
