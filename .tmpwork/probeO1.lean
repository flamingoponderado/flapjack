import Flapjack.FiniteMap.UnionExact
import Flapjack.FiniteMap.DomainExact

@[expose] public section

namespace Flapjack

open Classical

theorem funionFupdate2 {α β : Type} [DecidableEq α] (f g : HolFiniteMapExact α β)
    (x : α) (y : β) :
    HolFiniteMapExact.union f (HolFiniteMapExact.updateEq g (x, y)) =
      if x ∈ f.domain then HolFiniteMapExact.union f g
      else HolFiniteMapExact.updateEq (HolFiniteMapExact.union f g) (x, y) := by
  by_cases hx : x ∈ f.domain
  · rw [if_pos hx]
    have hfx : f.lookup x ≠ none := hx
    apply HolFiniteMapExact.ext
    · funext k
      by_cases hk : k = x
      · subst hk
        cases hfl : f.lookup x with
        | none => exact absurd hfl hfx
        | some v =>
          simp [HolFiniteMapExact.union, HolFiniteMapExact.updateEq, FUPDATE_HOL, hfl]
      · simp [HolFiniteMapExact.union, HolFiniteMapExact.updateEq, FUPDATE_HOL, hk]
    · exact Subsingleton.elim _ _
  · rw [if_neg hx]
    have hfx : f.lookup x = none := by
      cases hfl : f.lookup x with
      | none => rfl
      | some v => exact absurd ⟨v, hfl⟩ hx
    apply HolFiniteMapExact.ext
    · funext k
      by_cases hk : k = x
      · subst hk
        simp [HolFiniteMapExact.union, HolFiniteMapExact.updateEq, FUPDATE_HOL, hfx]
      · simp [HolFiniteMapExact.union, HolFiniteMapExact.updateEq, FUPDATE_HOL, hk]
    · exact Subsingleton.elim _ _

end Flapjack
