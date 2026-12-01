import Flapjack.Pancake.Semantics.PanItree.Theorems

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL sizeOfShapeWithContextHOL)
open Flapjack.Basis.Pure.MlString

example {width : Nat} [NeZero width] (state : PanBStateFiniteExact width) (tag text : MlS) :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.annot tag text) state =
      ret (.inr (none, state)) :=
  (holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
    (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
    (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
    state tag text).2.2.2.1

end Flapjack
