import Flapjack.Pancake.Semantics.LoopProps.EveryProg

example (a b : Nat) (h : a = b) : True := by
  set c := a + b with hc
  trivial
