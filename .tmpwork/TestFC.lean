import Flapjack.Pancake.Semantics.LoopProps.EveryProg
import Flapjack.Pancake.Semantics.LoopSemStateExact.Evaluate

open Flapjack
open Flapjack.LoopSemStateFiniteExact

example {width : Nat} [NeZero width] {F : Type} (p : HolLoopProg width)
    (st : LoopSemStateFiniteExact width F) (r : Option (LoopResultExact width))
    (t : LoopSemStateFiniteExact width F)
    (h : (match _hf : fixClock st (evaluate p st) with
          | (some (.result v), s') => (some .error, s')
          | _ => (some .timeOut, st)) = (r, t)) : True := by
  simp only [fix_clock_evaluate] at h
  trivial
