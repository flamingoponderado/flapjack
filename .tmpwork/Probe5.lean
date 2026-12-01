import Flapjack.Compiler.Backend.Semantics.ClosProps.InstallStep

example (l : List Nat) (h : l.length = 2) : ∃ a b, l = [a, b] := by
  exact List.length_eq_two.mp h
