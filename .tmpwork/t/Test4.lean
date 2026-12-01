mutual
inductive T : Nat → Prop
  | base : T 0
  | step (n : Nat) (h : TPair n n) : T (n + 1)
inductive TPair : Nat → Nat → Prop
  | intro (n m : Nat) (h1 : T n) (h2 : T m) : TPair n m
end

example (n : Nat) (h : T n) : True := by
  induction h with
  | base => trivial
  | step n h ih => trivial
