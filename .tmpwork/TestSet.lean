structure S where
  a : Nat
  b : Nat

example (s0 : S) (x y : Nat) (h : (id ({ s0 with a := x, b := y })).a = 3) : True := by
  set st1 := ({ s0 with a := x,
    b := y }) with hst1
  trivial
