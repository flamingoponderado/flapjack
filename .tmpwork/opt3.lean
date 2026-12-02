import Mathlib.Data.Option.Basic
example (b : Nat) : Option.bind (some b) (fun x => some (x+1)) = some (b+1) := by
  simp only [Option.bind_some]
example (b : Nat) (ba : List Nat) (h : (do let byte ← some b; let rest ← (none : Option (List Nat)); pure (byte :: rest)) = some ba) : False := by
  simp at h
