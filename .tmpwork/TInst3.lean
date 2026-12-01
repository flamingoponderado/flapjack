import Flapjack

open Flapjack
namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

theorem evalInstIrrelTest {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) (h1 h2 : DecidablePred state.memaddrs)
    (e : ExpHOL width) :
    @evalBStateHOLFinite width _ state h1 e = @evalBStateHOLFinite width _ state h2 e := rfl

end Flapjack
