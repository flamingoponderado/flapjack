import Flapjack.Pancake.Semantics.PanItree.BState
import Flapjack.Pancake.Semantics.PanSemStateEval
open Flapjack
namespace Flapjack
noncomputable def test5 {w : Nat} [NeZero w] (s : PanBStateFiniteExact w)
    (addr : RiscV.Word w) (bs : List (BitVec 8)) :
    Option (PanSemResultExact w) × PanBStateFiniteExact w :=
  letI := Classical.propDecidable
  (none, { s with memory :=
    panWriteBytearrayWord8HOL addr bs s.memory
      s.memaddrs s.be })
end Flapjack
