inductive V where
  | val (x : Nat)
  | other

example (o : Option V) : True := by
  cases o with
  | none => trivial
  | some (.val n) => trivial
  | some .other => trivial
