import Flapjack.Pancake.Semantics.PanItree.Theorems

namespace Flapjack
open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL sizeOfShapeWithContextHOL)
open PanSemStateFiniteExact

private theorem retNeTauIter {α ε ρ : Type} (a : ρ) (n : Nat) (b : ρ) :
    (ret a : HolItree α ε ρ) ≠ tau ((tau^[n]) (ret b)) := by
  exact itree_distinct.1 a _

example {width : Nat} [NeZero width] (state : PanBStateFiniteExact width) (m : Nat)
    (x : PanItreePayload width)
    (h : (ret (.inr (some .error, state) : PanItreePayload width) :
        HolItree (PanItreePayload width) (HolFfiName × List (BitVec 8) × List (BitVec 8))
          (PanItreePayload width)) =
      tau ((tau^[m]) (ret x))) :
    ∃ y : Option (PanSemResultExact width) × PanBStateFiniteExact width, x = .inr y := by
  exact absurd h (retNeTauIter _ _ _)

end Flapjack
