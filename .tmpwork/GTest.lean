import Flapjack.Pancake.Semantics.PanItree.Theorems

example (o : Option Nat) (h : o = some 3) : True := by
  generalize hl : o = lo at h
  cases lo with
  | none => trivial
  | some _ => trivial

example (o : Option Nat) (h : o = some 3) : True := by
  set lo := o with hl
  cases lo with
  | none => trivial
  | some _ => trivial
