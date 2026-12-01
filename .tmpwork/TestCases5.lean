inductive R where
  | a (n : Nat)
  | «break» (n : Nat)
  | b

example (x : Option R) : True := by
  rcases x with _ | ⟨.a n⟩ | ⟨«break» n⟩ | ⟨.b⟩
  · trivial
  · trivial
  · trivial
  · trivial
