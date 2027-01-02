module

public import Flapjack.FiniteMap.DrestrictExact

@[expose] public section

/-!
# Finite-map `FDIFF` over the canonical finite-support carrier

Counterpart of `FDIFF_def` from `HOL/src/finite_maps/finite_mapScript.sml`:
`FDIFF f1 s = DRESTRICT f1 (COMPL s)`.
-/

namespace Flapjack.HolFiniteMapExact

/-- Independent raw lookup codec for `FDIFF`. -/
noncomputable def fdiffRaw {α β : Type} (lookup : α → Option β) (s : Set α)
    (key : α) : Option β := by
  classical
  exact if key ∈ s then none else lookup key

/-- HOL `FDIFF_def`: keep exactly the bindings whose keys are outside `s`.
    The finite-support carrier represents HOL's `DRESTRICT` by `drestrict`. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FDIFF_def"
  (fmap_as_finite_support_result)]
noncomputable def fdiff {α β : Type} (map : HolFiniteMapExact α β) (s : Set α) :
    HolFiniteMapExact α β :=
  drestrict map {k | k ∉ s}

/-- The canonical `FDIFF` agrees with the independent raw lookup. -/
theorem holFmapAsFiniteSupportResultWitness_fdiff {α β : Type}
    (map : HolFiniteMapExact α β) (s : Set α) (key : α) :
    (fdiff map s).lookup key = fdiffRaw map.lookup s key := by
  classical
  rw [fdiff, flookupDrestrict, fdiffRaw]
  by_cases hk : key ∈ s
  · have hk' : key ∉ {x | x ∉ s} := fun h => h hk
    rw [ite_eq_right hk', ite_eq_left hk]
  · have hk' : key ∈ {x | x ∉ s} := hk
    rw [ite_eq_left hk', ite_eq_right hk]

open Classical in
/-- Lookup characterization of `FDIFF`, proved from `FLOOKUP_DRESTRICT`. -/
theorem lookup_fdiff {α β : Type} (map : HolFiniteMapExact α β) (s : Set α) (k : α) :
    (fdiff map s).lookup k = if k ∈ s then none else map.lookup k := by
  rw [fdiff, flookupDrestrict]
  by_cases hk : k ∈ s
  · have hk' : k ∉ {x | x ∉ s} := fun h => h hk
    rw [ite_eq_right hk', ite_eq_left hk]
  · have hk' : k ∈ {x | x ∉ s} := hk
    rw [ite_eq_left hk', ite_eq_right hk]

end Flapjack.HolFiniteMapExact
