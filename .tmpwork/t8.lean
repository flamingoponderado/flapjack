example (x : Option Nat) :
    True ∧
      True ∧
      True := by
  simp only []
      cases x with
      | none => exact ⟨trivial, trivial, trivial⟩
      | some n => exact ⟨trivial, trivial, trivial⟩
