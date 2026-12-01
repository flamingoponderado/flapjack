import Flapjack.Pancake.Semantics.LoopProps.EveryProg
import Flapjack.Pancake.Semantics.LoopSemStateExact.Evaluate

open Flapjack
open Flapjack.LoopSemStateFiniteExact

example {width : Nat} [NeZero width] {F : Type} (s : LoopSemStateFiniteExact width F)
    (returns : Option (List Nat × NumSet)) (target : Option Nat) (arguments : List Nat)
    (handler : Option (Nat × HolLoopProg width × HolLoopProg width × NumSet))
    (res : Option (LoopResultExact width)) (t : LoopSemStateFiniteExact width F)
    (h : evaluate (.call returns target arguments handler) s = (res, t))
    (h2 : evaluate (.call returns target arguments handler) s = (res, t))
    (ih : ∀ (p' : HolLoopProg width) (s' : LoopSemStateFiniteExact width F),
      Prod.Lex (· < ·) (· < ·) (s'.clock, sizeOf p')
        (s.clock, sizeOf (HolLoopProg.call returns target arguments handler)) →
      True) : True := by
  rw [evaluate] at h
  cases hgv : Flapjack.LoopSemStateFiniteExact.getVars arguments s with
  | none => trivial
  | some argvals =>
      rw [hgv] at h
      cases hfc : Flapjack.LoopSemStateFiniteExact.findCode target argvals s.code with
      | none => trivial
      | some found => trivial
