example (x : Option Nat) : True := by
  cases h : (some
      (1 : Nat)) with
  | none => trivial
  | some n =>
      cases h2 : (some
          (n + 1)) with
      | none => trivial
      | some m => trivial
