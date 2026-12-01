import Flapjack

open Flapjack
namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

theorem holLtreeSimps {σ : Type} {width : Nat} [NeZero width] {γ₁ γ₂ γ₃ : Type}
    (fs : HolFst σ) :
    (∀ r : PanItreePayload width,
      holLtree (γ := γ₁) fs (ret r) =
        (ret r : HolItree γ₁ (HolFfiName × List (BitVec 8) × List (BitVec 8))
          (PanItreePayload width))) ∧
    (∀ u : HolItree (PanItreePayload width)
        (HolFfiName × List (BitVec 8) × List (BitVec 8)) (PanItreePayload width),
      holLtree (γ := γ₂) fs (tau u) = tau (holLtree (γ := γ₂) fs u)) ∧
    (∀ (s : HolFfiName) (c ws : List (BitVec 8))
        (g : PanItreePayload width → HolItree (PanItreePayload width)
          (HolFfiName × List (BitVec 8) × List (BitVec 8)) (PanItreePayload width)),
      holLtree (γ := γ₃) fs (vis (s, c, ws) g) =
        (match fs.1 s fs.2 c ws with
        | .ret fs' ws' =>
            if ws.length = ws'.length then
              tau (holLtree (γ := γ₃) (fs.1, fs') (g (.inl (.inr ws'))))
            else tau (holLtree (γ := γ₃) fs (g (.inl (.inl .failed))))
        | .final outcome => tau (holLtree (γ := γ₃) fs (g (.inl (.inl outcome)))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [holLtree, holIter_thm]
    simp only [holFirstStep_ret, holBind_thm.1]
  · intro u
    rw [holLtree, holIter_thm]
    simp only [holFirstStep_tau, holBind_thm.1]
    rw [holLtree]
  · intro s c ws g
    rw [holLtree, holIter_thm]
    simp only [holFirstStep_vis]
    cases h : fs.1 s fs.2 c ws with
    | ret fs' ws' =>
        simp only []
        split
        · simp only [holBind_thm.1]
          rw [holLtree]
        · simp only [holBind_thm.1]
          rw [holLtree]
    | final outcome =>
        simp only []
        simp only [holBind_thm.1]
        rw [holLtree]


theorem holLtreeTau {σ : Type} {width : Nat} [NeZero width] (fs : HolFst σ)
    (u : HolItree (PanItreePayload width)
      (HolFfiName × List (BitVec 8) × List (BitVec 8)) (PanItreePayload width)) :
    holLtree (γ := PanItreePayload width) fs (tau u) =
      tau (holLtree (γ := PanItreePayload width) fs u) :=
  holLtreeTau fs u

theorem holLtreeRet {σ : Type} {width : Nat} [NeZero width] (fs : HolFst σ)
    (r : PanItreePayload width) :
    holLtree (γ := PanItreePayload width) fs (ret r) = ret r :=
  holLtreeRet fs r

set_option maxHeartbeats 800000 in
example {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (u : HolItree (PanItreePayload width)
      (HolFfiName × List (BitVec 8) × List (BitVec 8)) (PanItreePayload width)) :
    holDiv fs (tau u) ↔ holDiv fs u := by
  constructor
  · intro h n r hr
    exact h (n + 1) r (by
      rw [holLtreeTau fs, hr, Function.iterate_succ_apply'])
  · intro h n r hr
    cases n with
    | zero =>
        rw [holLtreeTau fs] at hr
        exact absurd hr (itree_distinct.1 r _).symm
    | succ k =>
        rw [holLtreeTau fs] at hr
        rw [Function.iterate_succ_apply'] at hr
        exact h k ((itree_11.2.1 _ _).mp hr)

set_option maxHeartbeats 800000 in
example {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (r : PanItreePayload width) :
    ¬ holDiv fs (ret r) := by
  intro h
  have hstep : holLtree (γ := PanItreePayload width) fs (ret r) ≠ ret r := h 0 r
  rw [holLtreeRet fs] at hstep
  exact hstep rfl

end Flapjack
