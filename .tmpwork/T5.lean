import Flapjack.Pancake.Semantics.PanSem.DecExact
import Flapjack.FfiHOL
open Flapjack
namespace Flapjack
def test3 {w : Nat} [NeZero w] (f : MlS) (cs bs : List (BitVec 8)) (o : HolFfiOutcome) :
    Option (PanSemResultExact w) :=
  some (.finalFfi ({ name := HolFfiName.extCall f, configuration := cs, bytes := bs, outcome := o }))
end Flapjack
