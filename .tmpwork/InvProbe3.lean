import Flapjack.Pancake.Semantics.PanItree.Theorems
import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockEq

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

namespace Flapjack

example {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (a b : ShapeHOL) (name : MlS) (v : ValueHOL width)
    (hse : shapeEqHOL a b = true)
    (hval : isValidValueBState s VarKind.local name v = false) :
    (shapeEqHOL a b && isValidValueHOLExact (extHOL s k ffi).toExact VarKind.local name v) =
      false := by
  rw [hse, hval]
  trace_state
  sorry

end Flapjack
