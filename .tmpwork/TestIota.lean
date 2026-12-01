example (A B : Nat) (res t : Nat) (h : (match (none : Option Nat) with
    | none => (A, res)
    | some x => (B, x)) = (res, t)) : A = res := by
  simp only [] at h
  simp only [Prod.mk.injEq] at h
  exact h.1

example (A B : Nat) (res t : Nat) (h : (match (none : Option Nat) with
    | none => (A, res)
    | some x => (B, x)) = (res, t)) : A = res := by
  dsimp only at h
  simp only [Prod.mk.injEq] at h
  exact h.1
