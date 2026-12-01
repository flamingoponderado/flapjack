import Flapjack.FiniteMap.DomainExact
import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact

@[expose] public section

namespace Flapjack

theorem holFmapAsFiniteSupportParamWitness_fdomFlookupHOL_f {α β : Type}
    (f : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup f) f.finiteSupport = f := by
  cases f
  rfl

theorem fdomFlookupHOL {α β : Type} (f : HolFiniteMapExact α β) (x : α) :
    x ∈ f.domain ↔ ∃ v, f.lookup x = some v := by
  show f.lookup x ≠ none ↔ ∃ v, f.lookup x = some v
  constructor
  · intro h
    cases hx : f.lookup x with
    | none => exact absurd hx h
    | some v => exact ⟨v, rfl⟩
  · rintro ⟨v, hv⟩
    rw [hv]
    simp

end Flapjack
