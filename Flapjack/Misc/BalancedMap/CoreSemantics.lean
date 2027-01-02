module

public import Flapjack.Misc.BalancedMap.InvariantSemantics
public import Flapjack.FiniteMap.MapKeys

@[expose] public section

/-!
# Balanced-map core semantic theorems

Ports `empty_thm` and `singleton_thm` from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:987-1002`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

theorem holFmapAsFiniteSupportEmptyWitness_emptyThm {κ γ : Type} (query : Set κ) :
    (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) γ).lookup query = none := rfl

/-- HOL `empty_thm`: the empty tree satisfies the invariant and maps to the
empty finite map. The independent payload types of the two conjuncts are kept. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "empty_thm"
  (fmap_as_finite_support_empty)]
theorem emptyThm {κ β γ : Type} (cmp : κ → κ → Ordering) :
    invariant cmp (empty : Map κ β) ∧
      toFmap cmp (empty : Map κ γ) =
        (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) γ) := by
  constructor
  · trivial
  · rfl

theorem holFmapAsFiniteSupportEmptyWitness_singletonThm {κ β : Type} (query : Set κ) :
    (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) β).lookup query = none := rfl

open Classical in
/-- HOL `singleton_thm`: the singleton tree satisfies the invariant and maps to
the empty finite map updated at the key's comparator class. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "singleton_thm"
  (fmap_as_finite_support_empty)]
theorem singletonThm {κ β : Type} (cmp : κ → κ → Ordering) (key : κ) (value : β) :
    invariant cmp (singleton key value) ∧
      toFmap cmp (singleton key value) =
        (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) β).updateEq
          (keySet cmp key, value) := by
  constructor
  · simp [singleton, invariant, keyOrdered, balanced, structureSize, size]
  · have hunion : (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) β).union
        (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) β) =
        HolFiniteMapExact.empty := by
      apply HolFiniteMapExact.ext_lookup
      intro q
      simp only [HolFiniteMapExact.lookup_union]
      rfl
    simp [toFmap, singleton, hunion]

end Flapjack.Misc.BalancedMap
