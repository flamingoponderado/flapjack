import Flapjack.Pancake.Semantics.PanItree.EquivMrec

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

set_option pp.explicit true in
example {width : Nat} {σ : Type} [NeZero width]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ)
    (s' : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (hExt : s = extHOL s' k ffi) :
    True := by
  have hEval :=
    (evaluateHOLFiniteState (extHOL s' k ffi) (.store destination source)).2
  trace_state
  trivial
