import Flapjack

open Flapjack
namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

example {width : Nat} [NeZero width] (state : PanBStateFiniteExact width)
    [h : DecidablePred state.memaddrs] (e : ExpHOL width) :
    @evalBStateHOLFinite width _ state h e =
      @evalBStateHOLFinite width _ state (Classical.propDecidable (∀ a, a ∈ state.memaddrs)) e := by
  simp

end Flapjack
