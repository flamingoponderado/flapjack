import Flapjack

open Flapjack
namespace Flapjack

example {α ε ρ : Type} (b : ρ) (t : HolItree α ε ρ) (hr : tau t = ret b) : ∃ y : ρ, b = y := by
  first
  | obtain rfl := (itree_11.1 _ b).mp hr
    exact ⟨_, rfl⟩
  | exact absurd hr (itree_distinct.2.1 b _ _).symm
  | exact absurd hr (itree_distinct.1 b _).symm

end Flapjack
