import Flapjack

open Flapjack
namespace Flapjack

private theorem holVisNeRet' {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) (r : ρ) :
    (vis e g : HolItree α ε ρ) ≠ ret r :=
  (itree_distinct.2.1 r e g).symm

private theorem holTauNeRet' {α ε ρ : Type} (t : HolItree α ε ρ) (r : ρ) :
    (tau t : HolItree α ε ρ) ≠ ret r :=
  (itree_distinct.1 r t).symm

example {α ε : Type} {γ δ : Type} (e : ε) (g : α → HolItree α ε (γ ⊕ δ)) (r : γ ⊕ δ)
    (hr : (vis e g : HolItree α ε (γ ⊕ δ)) = ret r) : ∃ y : δ, r = .inr y := by
  try simp only [holVisNeRet', holTauNeRet'] at hr
  all_goals exact ⟨_, ((itree_11.1 _ r).mp hr).symm⟩

example {α ε : Type} {γ δ : Type} (v : δ) (r : γ ⊕ δ)
    (hr : (ret (.inr v) : HolItree α ε (γ ⊕ δ)) = ret r) : ∃ y : δ, r = .inr y := by
  try simp only [holVisNeRet', holTauNeRet'] at hr
  all_goals exact ⟨_, ((itree_11.1 _ r).mp hr).symm⟩

end Flapjack
