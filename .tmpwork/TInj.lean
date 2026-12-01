import Flapjack

open Flapjack
namespace Flapjack

example {α ε ρ : Type} (a b : ρ) (h : (ret a : HolItree α ε ρ) = ret b) : ∃ y : ρ, b = y := by
  exact ⟨_, ((itree_11.1 a b).mp h).symm⟩

example {α ε ρ : Type} (a b : ρ) (h : (ret a : HolItree α ε ρ) = ret b) : ∃ y : ρ, b = y := by
  first
  | obtain rfl := (itree_11.1 _ b).mp h
    exact ⟨_, rfl⟩
  | exact absurd h (itree_distinct.2.1 b _ _).symm
  | exact absurd h (itree_distinct.1 b _).symm

example {α ε ρ : Type} (b : ρ) (t : HolItree α ε ρ) (h : tau t = ret b) : ∃ y : ρ, b = y := by
  first
  | obtain rfl := (itree_11.1 _ b).mp h
    exact ⟨_, rfl⟩
  | exact absurd h (itree_distinct.2.1 b _ _).symm
  | exact absurd h (itree_distinct.1 b _).symm

end Flapjack
