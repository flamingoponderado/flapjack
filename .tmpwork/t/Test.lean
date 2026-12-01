inductive T : Nat → Prop
  | base : T 0
  | step (n : Nat) (h : T n ∧ T n) : T (n + 1)

example (n : Nat) (h : T n) : T (n + 1) := by
  induction h with
  | base => exact T.step 0 ⟨T.base, T.base⟩
  | step n h ih1 ih2 => exact T.step n ⟨ih1, ih2⟩
