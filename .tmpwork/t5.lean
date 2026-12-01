inductive V where
  | val (w : Nat)
  | r (f : Nat)

example (x : Option V) :
    True ∧
      True ∧
      True := by
          cases x with
          | none => exact ⟨trivial, trivial, trivial⟩
          | some v =>
              cases v with
              | val w => exact ⟨trivial, trivial, trivial⟩
              | r f => exact ⟨trivial, trivial, trivial⟩
