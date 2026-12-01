inductive W where
  | word (a : Nat)
inductive V where
  | val (w : W)
  | r (f : Nat)
  | n (s : Nat)

example (v : V) : True := by
  match v with
  | .val (.word a) => trivial
  | .r f => trivial
  | .n s => trivial
