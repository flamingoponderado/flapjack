import Flapjack

open Flapjack
namespace Flapjack

example {width : Nat} [NeZero width] {β : Type}
    (state : PanBStateFiniteExact width)
    (x : β ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width))
    (hr : (ret (Sum.inr (none, state)) : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (β ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width))) = ret x) :
    ∃ y : Option (PanSemResultExact width) × PanBStateFiniteExact width, x = .inr y := by
  first
  | obtain rfl := (itree_11.1 _ x).mp hr
    exact ⟨_, rfl⟩
  | exact absurd hr (itree_distinct.2.1 x _ _).symm
  | exact absurd hr (itree_distinct.1 x _).symm

end Flapjack
