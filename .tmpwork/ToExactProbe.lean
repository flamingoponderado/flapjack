import Flapjack.Pancake.Semantics.PanItree.Theorems
import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockEq

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

namespace Flapjack

example {width : Nat} {σ : Type} [NeZero width] (s : PanBStateFiniteExact width)
    (k : Nat) (ffi : HolFfiState σ) :
    (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a)) =
      (fun a => Classical.propDecidable ((extHOL s k ffi).toExact.memaddrs a)) := rfl

end Flapjack
