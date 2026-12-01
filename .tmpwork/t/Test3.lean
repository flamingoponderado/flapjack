inductive T : Nat → Prop
  | base : T 0
  | step (n : Nat) (h : T n) : T (n + 1)

inductive TPair : Nat → Nat → Prop
  | intro (n m : Nat) (h1 : T n) (h2 : T m) : TPair n m

inductive U : Nat → Prop
  | u0 : U 0
  | u1 (n m : Nat) (h : TPair n m) : U (n + m)

example (n : Nat) (h : U n) : U (n + 1) := by
  induction h with
  | u0 => exact U.u0
  | u1 n m h => exact U.u0
