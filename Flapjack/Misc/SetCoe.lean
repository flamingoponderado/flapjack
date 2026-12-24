module

public import Mathlib.Data.Set.Defs

@[expose] public section

/-! Compatibility coercions between Mathlib `Set α` and predicate sets
`α → Prop`, preserving the HOL predicate-set rendering used throughout
Flapjack after Mathlib made `Set` a wrapper structure. -/

namespace Flapjack

/-- View a predicate set as a `Set`. -/
instance instCoePredSet {α : Type} : Coe (α → Prop) (Set α) := ⟨Set.ofPred⟩

/-- View a `Set` as its membership predicate. -/
instance instCoeSetPred {α : Type} : Coe (Set α) (α → Prop) := ⟨fun s x => x ∈ s⟩

end Flapjack
