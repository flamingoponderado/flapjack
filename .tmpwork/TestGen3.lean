structure S where
  a : Nat
  b : Nat

example (s0 : S) (x : Nat) (h : (id ({ s0 with a := x })).a = 3) : True := by
  generalize hst1 : ({ s0 with a := x }) = st1
    at h
  trivial
