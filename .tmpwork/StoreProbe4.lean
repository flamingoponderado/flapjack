import Flapjack.Pancake.Semantics.PanItree.EquivMrec

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

set_option pp.explicit true in
example {width : Nat} {σ : Type} [NeZero width]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ)
    (s' : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
    (hEval : evaluateHOLFiniteState (extHOL s' k ffi) (.store destination source) = (res, t)) :
    True := by
  classical
  rw [evaluateHOLFiniteState_store] at hEval
  rw [evalExtClassicalMemaddrs s' k ffi destination] at hEval
  trace_state
  trivial
