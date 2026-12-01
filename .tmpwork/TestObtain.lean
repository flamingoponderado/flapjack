example (A : Nat) (res t : Nat) (h : (A, res) = (res, t)) : A = res := by
  obtain ⟨rfl, rfl⟩ := h
  rfl

example (A : Nat) (res t : Nat)
    (h : (match (none : Option Nat) with | none => (A, res) | some x => (x, x)) = (res, t)) :
    A = res := by
  simp only [] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl
