opaque f : Nat → Option Nat

example (res t : Nat) (h : (match f 1 with | none => (0,1) | some v => (v,2)) = (res,t)) : True := by
  cases hf : f 1 with
  | none => trivial
  | some v => trivial

example (res t : Nat) (h : (match f 1 with | none => (0,1) | some v => (v,2)) = (res,t)) : True := by
  split at h
  · trivial
  · trivial
