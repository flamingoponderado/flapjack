inductive R where
  | a (n : Nat)
  | «break» (n : Nat)
  | b

example (x : Option R) : True := by
  cases x with
  | some (.a n) => trivial
  | some («break» n) => trivial
  | some .b => trivial
  | none => trivial
