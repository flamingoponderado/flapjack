import Flapjack

example : ∃ y : Nat, (5 : Nat) = y := by simp
example : ∃ y : Nat, (Sum.inr 5 : Nat ⊕ Nat) = Sum.inr y := by simp
example : ∃ y : Nat, (Sum.inr 5 : Nat ⊕ Nat) = .inr y := by simp
example (r : Nat ⊕ Nat) (h : (Sum.inr 5 : Nat ⊕ Nat) = r) : ∃ y : Nat, r = .inr y := by
  simp_all only [Sum.inr.injEq]
