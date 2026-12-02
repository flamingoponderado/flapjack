example (a : Nat) (b : List Nat) (h : a = b.length) : True := by
  revert b a
  intro x y
  trace_state
  trivial
