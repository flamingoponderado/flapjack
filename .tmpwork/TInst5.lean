import Flapjack

open Flapjack
namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

example {width : Nat} [NeZero width] (state : PanBStateFiniteExact width) :
    DecidablePred state.memaddrs := Classical.propDecidable

example {width : Nat} [NeZero width] (state : PanBStateFiniteExact width) :
    (∀ a, Decidable (state.memaddrs a)) := Classical.propDecidable

end Flapjack
