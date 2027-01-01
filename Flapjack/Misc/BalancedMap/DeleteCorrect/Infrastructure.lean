module

public import Flapjack.Misc.BalancedMap.Delete
public import Flapjack.Misc.BalancedMap.InvariantSemantics
public import Flapjack.Misc.BalancedMap.CardinalityCorrect
public import Flapjack.Misc.BalancedMap.OrderTrans
public import Flapjack.Misc.BalancedMap.AlmostBalanceCorrect
public import Flapjack.Misc.BalancedMap.RotationCorrect.BalanceLCorrect
public import Flapjack.Misc.BalancedMap.RotationCorrect.BalanceRCorrect
public import Flapjack.FiniteMap.CardinalityExact
public import Flapjack.FiniteMap.DrestrictExact
public import Flapjack.FiniteMap.MapKeys

@[expose] public section

/-!
# Flapjack helpers for the balanced-map delete family

Untagged infrastructure shared by the ports of `deleteFindMin`,
`deleteFindMax`, `glue_thm`, `delete_thm` and `lookup_delete`. None of these
lemmas has a separate HOL declaration.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

open Classical in
/-- Lookup of the semantic map at a `Bin` constructor. -/
theorem toFmap_bin_lookup {κ ι ν : Type} (cmp : κ → ι → Ordering) (n : Nat)
    (root : κ) (value : ν) (left right : Map κ ν) (keys : Set ι) :
    (toFmap cmp (.bin n root value left right)).lookup keys =
      if keys = keySet cmp root then some value
      else
        match (toFmap cmp left).lookup keys with
        | none => (toFmap cmp right).lookup keys
        | some found => some found := by
  classical
  simp only [toFmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
    HolFiniteMapExact.lookup_union]
  split_ifs with h
  all_goals rfl

open Classical in
/-- Lookup of a map restricted to the domain with a single key removed. -/
theorem drestrict_domain_erase_lookup {α β : Type} (map : HolFiniteMapExact α β)
    (key query : α) :
    (HolFiniteMapExact.drestrict map (map.domain \ {key})).lookup query =
      if query = key then none else map.lookup query := by
  classical
  by_cases hq : query = key
  · subst hq
    have hnot : query ∉ map.domain \ {query} := by simp
    rw [HolFiniteMapExact.flookupDrestrict, ite_eq_right hnot]
    simp
  · by_cases hl : map.lookup query = none
    · have hnot : query ∉ map.domain \ {key} := by
        simp [HolFiniteMapExact.domain, hl]
      rw [HolFiniteMapExact.flookupDrestrict, ite_eq_right hnot, ite_eq_right hq]
      exact hl.symm
    · have hmem : query ∈ map.domain \ {key} := by
        simp [HolFiniteMapExact.domain, hq, hl]
      rw [HolFiniteMapExact.flookupDrestrict, ite_eq_left hmem, ite_eq_right hq]

/-- A lookup defined after `drestrict` was defined in the source map. -/
theorem drestrict_lookup_ne_none_imp {α β : Type} (map : HolFiniteMapExact α β)
    (r : Set α) (key : α)
    (h : (HolFiniteMapExact.drestrict map r).lookup key ≠ none) :
    map.lookup key ≠ none := by
  classical
  intro hnone
  rw [HolFiniteMapExact.flookupDrestrict] at h
  by_cases hmem : key ∈ r
  · simp [hmem, hnone] at h
  · simp [hmem] at h

/-- Domain of a finite map restriction. -/
theorem drestrict_domain {α β : Type} (map : HolFiniteMapExact α β) (r : Set α) :
    (HolFiniteMapExact.drestrict map r).domain = map.domain ∩ r := by
  ext key
  classical
  simp only [HolFiniteMapExact.domain, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [HolFiniteMapExact.flookupDrestrict]
  by_cases hmem : key ∈ r
  · simp [hmem]
  · simp [hmem]

/-- Cardinality after removing a defined key from the domain. -/
theorem card_drestrict_domain_erase_of_defined {α β : Type}
    (map : HolFiniteMapExact α β) (key : α) (hkey : map.lookup key ≠ none) :
    (HolFiniteMapExact.drestrict map (map.domain \ {key})).card = map.card - 1 := by
  classical
  have hdomain : (HolFiniteMapExact.drestrict map (map.domain \ {key})).domain =
      map.domain \ {key} := by
    rw [drestrict_domain]
    ext query
    simp only [HolFiniteMapExact.domain, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨h.1, h⟩
  have member : key ∈ map.domain_finite.toFinset := by
    simpa [HolFiniteMapExact.domain] using hkey
  have hfin : (HolFiniteMapExact.drestrict map (map.domain \ {key})).domain_finite.toFinset =
      map.domain_finite.toFinset.erase key := by
    ext query
    simp only [Set.Finite.mem_toFinset, Finset.mem_erase]
    rw [hdomain]
    constructor
    · rintro ⟨hdefined, hne⟩
      exact ⟨hne, hdefined⟩
    · rintro ⟨hne, hdefined⟩
      exact ⟨hdefined, hne⟩
  unfold HolFiniteMapExact.card
  rw [hfin, Finset.card_erase_of_mem member]

/-- Cardinality after removing an absent key from the domain. -/
theorem card_drestrict_domain_erase_of_absent {α β : Type}
    (map : HolFiniteMapExact α β) (key : α) (hkey : map.lookup key = none) :
    (HolFiniteMapExact.drestrict map (map.domain \ {key})).card = map.card := by
  classical
  have hdomain : (HolFiniteMapExact.drestrict map (map.domain \ {key})).domain =
      map.domain := by
    rw [drestrict_domain]
    ext query
    simp only [HolFiniteMapExact.domain, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      exact h.1
    · intro h
      refine ⟨h, h, ?_⟩
      intro hq
      have hqeq : query = key := by simpa using hq
      subst hqeq
      exact h hkey
  unfold HolFiniteMapExact.card
  congr 1
  ext query
  simp only [Set.Finite.mem_toFinset]
  rw [hdomain]

/-- Size change after restricting away a defined semantic key. -/
theorem size_drestrict_domain_erase_of_defined {κ ν : Type}
    (cmp : κ → κ → Ordering) (tree target : Map κ ν) (key : Set κ)
    (hgood : goodCmp cmp) (hinvTree : invariant cmp tree)
    (hinvTarget : invariant cmp target)
    (hmap : toFmap cmp target =
      HolFiniteMapExact.drestrict (toFmap cmp tree)
        ((toFmap cmp tree).domain \ {key}))
    (hkey : (toFmap cmp tree).lookup key ≠ none) :
    size target = size tree - 1 := by
  classical
  rw [sizeThm cmp target ⟨hgood, hinvTarget⟩, hmap,
    card_drestrict_domain_erase_of_defined _ key hkey,
    ← sizeThm cmp tree ⟨hgood, hinvTree⟩]

/-- Size change after restricting away an absent semantic key. -/
theorem size_drestrict_domain_erase_of_absent {κ ν : Type}
    (cmp : κ → κ → Ordering) (tree target : Map κ ν) (key : Set κ)
    (hgood : goodCmp cmp) (hinvTree : invariant cmp tree)
    (hinvTarget : invariant cmp target)
    (hmap : toFmap cmp target =
      HolFiniteMapExact.drestrict (toFmap cmp tree)
        ((toFmap cmp tree).domain \ {key}))
    (hkey : (toFmap cmp tree).lookup key = none) :
    size target = size tree := by
  classical
  rw [sizeThm cmp target ⟨hgood, hinvTarget⟩, hmap,
    card_drestrict_domain_erase_of_absent _ key hkey,
    ← sizeThm cmp tree ⟨hgood, hinvTree⟩]

/-- Size after restricting away one key is either unchanged or one smaller. -/
theorem size_drestrict_domain_erase_cases {κ ν : Type}
    (cmp : κ → κ → Ordering) (tree target : Map κ ν) (key : Set κ)
    (hgood : goodCmp cmp) (hinvTree : invariant cmp tree)
    (hinvTarget : invariant cmp target)
    (hmap : toFmap cmp target =
      HolFiniteMapExact.drestrict (toFmap cmp tree)
        ((toFmap cmp tree).domain \ {key})) :
    size target = size tree ∨ size target = size tree - 1 := by
  by_cases hkey : (toFmap cmp tree).lookup key = none
  · exact Or.inl
      (size_drestrict_domain_erase_of_absent cmp tree target key hgood hinvTree
        hinvTarget hmap hkey)
  · exact Or.inr
      (size_drestrict_domain_erase_of_defined cmp tree target key hgood hinvTree
        hinvTarget hmap hkey)

/-- A defined semantic key is ordered by the tree's key-order predicate. -/
theorem cmp_of_keyOrdered_mem {κ ν : Type} (cmp : κ → κ → Ordering) (hgood : goodCmp cmp)
    (key query : κ) (tree : Map κ ν) (result : Ordering)
    (horder : keyOrdered cmp key tree result)
    (hdefined : (toFmap cmp tree).lookup (keySet cmp query) ≠ none) :
    cmp key query = result :=
  (keySetCmpThm cmp key query result hgood).mp
    ((keyOrderedToFmap cmp key tree result hgood).mp horder (keySet cmp query) hdefined)

/-- A strict order excludes the root's own equivalence class from the map. -/
theorem lookup_keySet_none_of_keyOrdered {κ ν : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) (key : κ) (tree : Map κ ν) (result : Ordering)
    (horder : keyOrdered cmp key tree result) (hne : result ≠ .eq) :
    (toFmap cmp tree).lookup (keySet cmp key) = none := by
  by_contra hdefined
  have hcmp := cmp_of_keyOrdered_mem cmp hgood key key tree result horder hdefined
  exact hne (hcmp.symm.trans (hgood.1 key))

/-- Key ordering is preserved by restricting the semantic map. -/
theorem keyOrdered_of_toFmap_drestrict {κ ν : Type} (cmp : κ → κ → Ordering)
    (key : κ) (tree target : Map κ ν) (result : Ordering)
    (hgood : goodCmp cmp) (horder : keyOrdered cmp key tree result)
    (r : Set (Set κ))
    (hmap : toFmap cmp target = HolFiniteMapExact.drestrict (toFmap cmp tree) r) :
    keyOrdered cmp key target result := by
  apply (keyOrderedToFmap cmp key target result hgood).mpr
  intro keys hdefined
  rw [hmap] at hdefined
  have htree : (toFmap cmp tree).lookup keys ≠ none :=
    drestrict_lookup_ne_none_imp _ r keys hdefined
  exact (keyOrderedToFmap cmp key tree result hgood).mp horder keys htree

/-- Key ordering for an updated union of two trees order-equivalent under `key`. -/
theorem keyOrdered_of_toFmap_update {κ ν : Type} (cmp : κ → κ → Ordering)
    (key : κ) (left right target : Map κ ν) (rootKey : κ) (value : ν)
    (result : Ordering) (hgood : goodCmp cmp)
    (hleft : keyOrdered cmp key left result)
    (hright : keyOrdered cmp key right result)
    (hroot : cmp key rootKey = result)
    (hmap : toFmap cmp target =
      ((toFmap cmp left).union (toFmap cmp right)).updateEq
        (keySet cmp rootKey, value)) :
    keyOrdered cmp key target result := by
  classical
  apply (keyOrderedToFmap cmp key target result hgood).mpr
  intro keys hdefined
  rw [hmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL] at hdefined
  by_cases hkeys : keys = keySet cmp rootKey
  · subst hkeys
    exact (keySetCmpThm cmp key rootKey result hgood).mpr hroot
  · rw [ite_eq_right hkeys, HolFiniteMapExact.lookup_union] at hdefined
    cases hleftLookup : (toFmap cmp left).lookup keys with
    | some found =>
      exact (keyOrderedToFmap cmp key left result hgood).mp hleft keys
        (by
          rw [hleftLookup]
          simp)
    | none =>
      rw [hleftLookup] at hdefined
      have hrightDefined : (toFmap cmp right).lookup keys ≠ none := by
        simpa using hdefined
      exact (keyOrderedToFmap cmp key right result hgood).mp hright keys hrightDefined

end Flapjack.Misc.BalancedMap
