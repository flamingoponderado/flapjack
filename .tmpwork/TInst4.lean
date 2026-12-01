import Flapjack

open Flapjack
namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

example {width : Nat} [NeZero width] (state : PanBStateFiniteExact width)
    (h1 h2 : DecidablePred state.memaddrs) (e : ExpHOL width) :
    @evalBStateHOLFinite width _ state h1 e = @evalBStateHOLFinite width _ state h2 e := by
  simp only [evalBStateHOLFinite_eq_toExact]
  congr 1

end Flapjack
