inductive W where
  | word (a : Nat)
inductive V where
  | val (w : W)
  | r (f : Nat)

example (x : Option V) : True := by
  cases x with
  | none => trivial
  | some (.val (.word a)) => trivial
  | some (.r f) => trivial
