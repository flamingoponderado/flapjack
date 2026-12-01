import Flapjack

open Flapjack
namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

example {width : Nat} [NeZero width] (state : PanBStateFiniteExact width)
    [h : DecidablePred state.memaddrs] (arguments : List (ExpHOL width)) :
    arguments.mapM (evalBStateHOLFinite state) =
      arguments.mapM (fun e => @evalBStateHOLFinite width _ state
        (fun a => Classical.propDecidable (state.memaddrs a)) e) := by
  congr 1
  funext e
  simp only [evalBStateHOLFinite_eq_toExact]
  congr 1

end Flapjack
