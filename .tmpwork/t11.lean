inductive W where
  | word (a : Nat)
inductive V where
  | val (w : W)
  | r (f : Nat)
  | n (s : Nat) (t : Nat)

example (x : Option V) : True := by
  cases h : x with
  | none => trivial
  | some v =>
      match v with
      | .val (.word a) => trivial
      | .r f => trivial
      | .n s t => trivial
