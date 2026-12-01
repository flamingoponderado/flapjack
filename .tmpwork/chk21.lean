import Flapjack.FiniteMap.UnionExact
import Flapjack.FiniteMap.DomainExact

@[expose] public section

namespace Flapjack

open Classical

example {α β : Type} [DecidableEq α] (f g : HolFiniteMapExact α β) (x : α) (y : β) :
    HolFiniteMapExact.union f (HolFiniteMapExact.updateEq g (x, y)) =
      HolFiniteMapExact.union f g := by
  simp only [HolFiniteMapExact.union, HolFiniteMapExact.updateEq]
  rw [HolFiniteMapExact.mk.injEq]
  funext k
  by_cases hk : k = x
  · subst hk
    by_cases hfl : f.lookup x = none
    · simp [hfl]
    · cases hf : f.lookup x with
      | none => exact absurd hf hfl
      | some v => simp [hf]
  · simp [hk]

end Flapjack
