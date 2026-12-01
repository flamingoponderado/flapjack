inductive R where
  | a (n : Nat)
  | b

example (x : Option R) : True := by
  rcases x with _ | ⟨R.a n⟩ | ⟨R.b⟩
  · trivial
  · trivial
  · trivial
