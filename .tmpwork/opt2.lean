import Mathlib.Data.Option.Basic
example (b : Nat) (ba : List Nat) (h : (do let byte ← some b; let rest ← (none : Option (List Nat)); pure (byte :: rest)) = some ba) : False := by
  simp only [Option.bind_some, Option.bind_none] at h
  cases h
