inductive T : Nat → Prop
  | base : T 0
  | step (n : Nat) (h : T n) : T (n + 1)

def TPair (n m : Nat) : Prop := T n ∧ T m

inductive U : Nat → Prop
  | u0 : U 0
  | u1 (n m : Nat) (h : TPair n m) : U (n + m)

example (n : Nat) (h : U n) : U (n + 1) := by
  induction h with
  | u0 => exact U.u1 0 0 ⟨T.base, T.base⟩
  | u1 n m h => exact U.u1 n m h
