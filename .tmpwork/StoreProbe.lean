import Flapjack.Pancake.Semantics.PanItree.Theorems
import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockEq

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

namespace Flapjack

example {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (ffi : HolFfiState σ)
    (destination source : ExpHOL width)
    (hd : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) destination = none) :
    evaluateHOLFiniteState (extHOL s 0 ffi) (.store destination source) =
      (some .error, extHOL s 0 ffi) := by
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  dsimp only
  rw [← evalHOLFinite_eq_toExact]
  rw [← evalHOLFinite_eq_toExact]
  have hD : @evalHOLFinite width σ ‹NeZero width› (extHOL s 0 ffi)
      (fun a => Classical.propDecidable ((extHOL s 0 ffi).memaddrs a)) destination =
      @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) destination := rfl
  have hS : @evalHOLFinite width σ ‹NeZero width› (extHOL s 0 ffi)
      (fun a => Classical.propDecidable ((extHOL s 0 ffi).memaddrs a)) source =
      @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) source := rfl
  rw [hD]
  rw [hd]

end Flapjack
