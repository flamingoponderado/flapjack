import Flapjack.Pancake.Semantics.PanItree.Trace
import Flapjack.Pancake.Semantics.PanItree.Handlers

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.HolLList
open PanSemStateFiniteExact

theorem testPrefix0Eq {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanBStateFiniteExact width) :
    holTracePrefix0 fs (hProgItreeEvaluate p s) =
      holTracePrefix fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s) := by
  let F₁ : HolPtree width → HolItreeNext (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (Option (PanSemResultExact width) × PanBStateFiniteExact width) (HolPtree width) :=
    fun tree => match holFirstStep tree with
      | .ret result => .ret (match result with
          | .inr r => r
          | .inl _ => (some .error, s))
      | .tau inner => .tau inner
      | .vis event continuation => .vis event (fun answer => continuation (.inl answer))
  let F₂ : HolPtree width → HolItreeNext (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (Option (PanSemResultExact width) × PanBStateFiniteExact width) (HolPtree width) :=
    fun x => match holFirstStep x with
      | .ret r => .ret (match r with
          | .inl _ => (some .error, s)
          | .inr q => q)
      | .tau u => .tau u
      | .vis e g => .vis e (fun y => g (.inl y))
  have hF : F₁ = F₂ := by
    funext tree
    dsimp only [F₁, F₂]
    cases holFirstStep tree with
    | ret result =>
        cases result with
        | inl _ => rfl
        | inr _ => rfl
    | tau _ => rfl
    | vis _ _ => rfl
  rw [hProgItreeEvaluate]
  dsimp only
  show holTracePrefix0 fs
    (holUnfold F₁ (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s)) =
    holTracePrefix fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s)
  rw [hF]
  exact holTraceEqLemma fs (some .error, s)
    (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s)

end Flapjack
