module

public import Flapjack.FiniteMap.DomainExact
public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact
public import Mathlib.Data.Set.Defs

@[expose] public section

namespace Flapjack.HolFiniteMapExact

/-- Exact HOL `FRANGE_DEF` (`HOL/src/finite_maps/finite_mapScript.sml`):
`FRANGE f = {y | ∃ x. x ∈ FDOM f ∧ f⟨x⟩ = y}`. On the canonical carrier the
membership `x ∈ FDOM f` is `map.lookup x ≠ none`, so the set is exactly the
values the lookup returns. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FRANGE_DEF"
  (fmap_as_finite_support_parameters := [map])]
def range (map : HolFiniteMapExact α β) : Set β :=
  {value | ∃ key, map.lookup key = some value}

/-- Canonical-map witness for the `FRANGE_DEF` map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_range_map {α β : Type}
    (map : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup map) map.finiteSupport = map := by
  cases map
  rfl

end Flapjack.HolFiniteMapExact
