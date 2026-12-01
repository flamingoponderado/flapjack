opaque cr (x : Option Nat) : Option Nat × Nat

def g (x : Option Nat) : Option Nat × Nat :=
  match cr x with
  | (none, s) => (some 1, s)
  | r => r

example (res : Option Nat) (t : Nat) (h : g none = (res, t)) : True := by
  rw [g] at h
  split at h
  · trace_state
    sorry
  · trace_state
    sorry
