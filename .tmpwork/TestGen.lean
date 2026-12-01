structure S where
  a : Nat
  b : Nat

example (s0 : S) (x y : Nat) (h : (id ({ s0 with a := x, b := y })).a = 3) : True := by
  generalize hst1 : ({ s0 with a := x,
    b := y }) = st1 at h
  trivial
