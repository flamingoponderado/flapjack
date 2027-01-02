module

public import Flapjack.Misc.BalancedMap.Semantics
public import Flapjack.FiniteMap.DrestrictExact
public import Flapjack.FiniteMap.Comparison

@[expose] public section

/-!
# Balanced-map restriction vocabulary

Ports the restriction-set, restricted-domain and root-bound definitions
preceding `trim_thm` in
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:2127-2176`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

/-- HOL `restrict_set_def`: keys strictly between the optional bounds. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "restrict_set_def"]
def restrictSet {κ : Type} (cmp : κ → κ → Ordering) (lo hi : Option κ) : Set κ :=
  {k | optionCmp cmp lo (some k) = .lt ∧ optionCmp2 cmp (some k) hi = .lt}

/-- HOL `restrict_domain_def`: restrict a semantic finite map to the key-set
    classes of the keys inside the optional bounds. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "restrict_domain_def"
  (fmap_as_finite_support_result)]
noncomputable def restrictDomain {κ ν : Type} (cmp : κ → κ → Ordering)
    (lo hi : Option κ) (m : HolFiniteMapExact (Set κ) ν) :
    HolFiniteMapExact (Set κ) ν :=
  HolFiniteMapExact.drestrict m (Set.image (keySet cmp) (restrictSet cmp lo hi))

noncomputable def restrictDomainRaw {κ ν : Type}
    (m : HolFiniteMapExact (Set κ) ν) (r : Set (Set κ)) (query : Set κ) : Option ν := by
  classical
  exact if query ∈ r then m.lookup query else none

theorem holFmapAsFiniteSupportResultWitness_restrictDomain {κ ν : Type}
    (cmp : κ → κ → Ordering) (lo hi : Option κ)
    (m : HolFiniteMapExact (Set κ) ν) (query : Set κ) :
    (restrictDomain cmp lo hi m).lookup query =
      restrictDomainRaw m (Set.image (keySet cmp) (restrictSet cmp lo hi)) query := by
  exact HolFiniteMapExact.flookupDrestrict m
    (Set.image (keySet cmp) (restrictSet cmp lo hi)) query

open Classical in
/-- Lookup characterization of `restrictDomain` (Flapjack infrastructure). -/
theorem restrictDomain_lookup {κ ν : Type} (cmp : κ → κ → Ordering)
    (lo hi : Option κ) (m : HolFiniteMapExact (Set κ) ν) (query : Set κ) :
    (restrictDomain cmp lo hi m).lookup query =
      if query ∈ Set.image (keySet cmp) (restrictSet cmp lo hi) then
        m.lookup query else none :=
  HolFiniteMapExact.flookupDrestrict m _ query

/-- HOL `bounded_root_def`: every nonempty root lies inside the bounds. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "bounded_root_def"]
def boundedRoot {κ ν : Type} (cmp : κ → κ → Ordering) (lo hi : Option κ)
    (t : Map κ ν) : Prop :=
  ∀ s k v l r, t = .bin s k v l r → k ∈ restrictSet cmp lo hi

end Flapjack.Misc.BalancedMap
