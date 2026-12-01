opaque g : Nat → Option Nat
opaque f : Nat → Option Nat

example (res t : Nat)
    (h : (match g 1 with
          | none => (0,1)
          | some a => match f a with | none => (2,3) | some v => (v,4)) = (res,t)) : True := by
  cases hg : g 1 with
  | none => trivial
  | some a =>
      cases hf : f a with
      | none => trivial
      | some v => trivial
