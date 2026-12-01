import Flapjack

open Flapjack
namespace Flapjack

example {α ε : Type} {γ δ : Type} (e : ε) (g : α → HolItree α ε (γ ⊕ δ)) (r : γ ⊕ δ)
    (hr : (vis e g : HolItree α ε (γ ⊕ δ)) = ret r) : ∃ y : δ, r = .inr y := by
  try simp only [itree_distinct.2.1] at hr
  all_goals exact ⟨_, ((itree_11.1 _ r).mp hr).symm⟩

example {α ε : Type} {γ δ : Type} (v : δ) (r : γ ⊕ δ)
    (hr : (ret (.inr v) : HolItree α ε (γ ⊕ δ)) = ret r) : ∃ y : δ, r = .inr y := by
  try simp only [itree_distinct.2.1] at hr
  all_goals exact ⟨_, ((itree_11.1 _ r).mp hr).symm⟩

end Flapjack
