import Flapjack.Pancake.Semantics.PanItree.BState
import Flapjack.Pancake.Semantics.PanSem.StateExactFiniteMap
open Flapjack
namespace Flapjack
def testExt {width : Nat} {σ : Type} [NeZero width]
    (state : PanBStateFiniteExact width) (clock : Nat) (ffi : HolFfiState σ) :
    PanSemStateFiniteExact width σ :=
  { locals := state.locals
    globals := state.globals
    structs := state.structs
    code := state.code
    eshapes := state.eshapes
    memory := state.memory
    memaddrs := state.memaddrs
    shMemaddrs := state.shMemaddrs
    clock := clock
    be := state.be
    ffi := ffi
    baseAddr := state.baseAddr
    topAddr := state.topAddr }
end Flapjack
