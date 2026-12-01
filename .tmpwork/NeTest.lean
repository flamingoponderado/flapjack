import Flapjack.Pancake.Semantics.PanItree.Theorems

namespace Flapjack
open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL sizeOfShapeWithContextHOL)
open PanSemStateFiniteExact

abbrev EvT := HolFfiName × List (BitVec 8) × List (BitVec 8)

example {width : Nat} [NeZero width] (state : PanBStateFiniteExact width) (m : Nat)
    (x : PanItreePayload width)
    (h : (ret (.inr (some .error, state) : PanItreePayload width) :
        HolItree (PanItreePayload width) EvT (PanItreePayload width)) =
      tau ((tau^[m]) (ret x))) :
    ∃ y : Option (PanSemResultExact width) × PanBStateFiniteExact width, x = .inr y := by
  exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := EvT)).1 _ _)

end Flapjack
