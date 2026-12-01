import Flapjack

example {γ δ : Type} (v : δ) (r : γ ⊕ δ) (h : (Sum.inr v : γ ⊕ δ) = r) : ∃ y, r = .inr y := by
  simp_all

example {γ δ : Type} (v : δ) (r : γ ⊕ δ) (h : (Sum.inr v : γ ⊕ δ) = r) : ∃ y, r = .inr y := by
  subst h
  simp

example {γ δ : Type} (v : δ) (r : γ ⊕ δ) (h : r = Sum.inr v) : ∃ y, r = .inr y := by
  simp_all

example {γ δ : Type} (v : δ) (r : γ ⊕ δ) (h : r = Sum.inr v) : ∃ y, r = .inr y := by
  subst h
  exact ⟨_, rfl⟩
