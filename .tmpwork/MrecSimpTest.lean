import Flapjack.Pancake.Semantics.PanItree.Theorems

namespace Flapjack
open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL sizeOfShapeWithContextHOL)
open PanSemStateFiniteExact

example {width : Nat} [NeZero width] (state : PanBStateFiniteExact width) :
    holMrec hProgStep (ret (.inr (some .error, state) : PanItreePayload width)) =
      (ret (.inr (some .error, state) : PanItreePayload width) :
        HolItree (PanItreePayload width) (HolFfiName × List (BitVec 8) × List (BitVec 8))
          (PanItreePayload width)) := by
  simp only [holMrec_simps_ret]

end Flapjack
