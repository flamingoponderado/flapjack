opaque g : Nat → Option Nat
opaque h : Nat → Option (Nat × Nat)

example (res t : Nat)
    (hx : (match g 1 with
          | none => (0,1)
          | some a => match h a with | none => (2,3) | some (x,y) => (x, y)) = (res,t)) : True := by
  cases hg : g 1 with
  | none => trivial
  | some a =>
      cases hh : h a with
      | none => trivial
      | some p => trivial
