def cr (x : Option Nat) : Option Nat × Nat :=
  match x with
  | some v => (some v, 0)
  | r => (r, 1)

example (res : Option Nat) (t : Nat) (h : cr none = (res, t)) : True := by
  rw [cr] at h
  split at h
  · rename_i a b c d e
    sorry
  · rename_i a b c d e
    sorry
