import Flapjack.Pancake.Semantics.PanItree.Trace
import Flapjack.Pancake.Semantics.PanItree.Ltree

namespace Flapjack

open Flapjack.HolLList

theorem testTracePrefixBindDiv {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)))
    (k : ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)) →
      HolItree
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holDiv fs t → holTracePrefix fs (holBind t k) = holTracePrefix fs t := by
  intro hd
  unfold holTracePrefix
  congr 1
  refine (lunfold_bisimulation ?_ ?_ (fs.2, holBind t k) (fs.2, t)).mpr ?_
  refine ⟨fun y1 y2 => y1 = (y2.1, holBind y2.2 k) ∧ holDiv (fs.1, y2.1) y2.2,
    ⟨rfl, hd⟩, ?_⟩
  rintro y1 ⟨y2a, y2b⟩ ⟨hy1, hdiv⟩
  subst hy1
  cases hs : holFirstStep y2b with
  | ret r =>
      exfalso
      have h0 := hdiv 0 r
      rw [ret_of_holFirstStep hs, holLtreeRet] at h0
      exact h0 rfl
  | tau u =>
      right
      refine ⟨lnil, (y2a, holBind u k), (y2a, u), ?_, ?_, ?_⟩
      · rw [tau_of_holFirstStep hs, holBind_tau, holFirstStep_tau]
      · rw [tau_of_holFirstStep hs]
      · rw [tau_of_holFirstStep hs] at hdiv
        exact ⟨rfl, (holDivTau (fs.1, y2a) u).mp hdiv⟩
  | vis e g =>
      right
      rw [vis_of_holFirstStep hs, holBind_vis, holFirstStep_vis]
      rw [vis_of_holFirstStep hs] at hdiv
      dsimp only
      cases hm : fs.1 e.1 y2a e.2.1 e.2.2 with
      | ret fs' ws' =>
          dsimp only
          by_cases hlen : e.2.2.length = ws'.length
          · refine ⟨lcons { name := e.1, configuration := e.2.1, bytes := e.2.2.zip ws' } lnil,
              (fs', holBind (g (.inl (.inr ws'))) k), (fs', g (.inl (.inr ws'))),
              ?_, ?_, ?_⟩
            · rw [if_neg (by simp [hlen])]
            · rw [if_neg (by simp [hlen])]
            · refine ⟨rfl, ?_⟩
              have hstep : holLtree (γ := PanItreePayload width) (fs.1, y2a)
                  (vis (e.1, e.2.1, e.2.2) g) =
                  tau (holLtree (γ := PanItreePayload width) (fs.1, fs')
                    (g (.inl (.inr ws')))) := by
                have h2 := holLtreeVis (fs.1, y2a) e.1 e.2.1 e.2.2 g
                simp only [hm] at h2
                rw [if_pos hlen] at h2
                exact h2
              exact holDivTauStep (fs.1, y2a) (fs.1, fs')
                (vis (e.1, e.2.1, e.2.2) g) (g (.inl (.inr ws'))) hdiv hstep
          · refine ⟨lnil, (y2a, holBind (g (.inl (.inl .failed))) k),
              (y2a, g (.inl (.inl .failed))), ?_, ?_, ?_⟩
            · rw [if_pos hlen]
            · rw [if_pos hlen]
            · refine ⟨rfl, ?_⟩
              have hstep : holLtree (γ := PanItreePayload width) (fs.1, y2a)
                  (vis (e.1, e.2.1, e.2.2) g) =
                  tau (holLtree (γ := PanItreePayload width) (fs.1, y2a)
                    (g (.inl (.inl .failed)))) := by
                have h2 := holLtreeVis (fs.1, y2a) e.1 e.2.1 e.2.2 g
                simp only [hm] at h2
                rw [if_neg hlen] at h2
                exact h2
              exact holDivTauStep (fs.1, y2a) (fs.1, y2a)
                (vis (e.1, e.2.1, e.2.2) g) (g (.inl (.inl .failed))) hdiv hstep
      | final o =>
          dsimp only
          refine ⟨lnil, (y2a, holBind (g (.inl (.inl o))) k), (y2a, g (.inl (.inl o))),
            ?_, ?_, ?_⟩
          · rfl
          · rfl
          · refine ⟨rfl, ?_⟩
            have hstep : holLtree (γ := PanItreePayload width) (fs.1, y2a)
                (vis (e.1, e.2.1, e.2.2) g) =
                tau (holLtree (γ := PanItreePayload width) (fs.1, y2a)
                  (g (.inl (.inl o)))) := by
              have h2 := holLtreeVis (fs.1, y2a) e.1 e.2.1 e.2.2 g
              simp only [hm] at h2
              exact h2
            exact holDivTauStep (fs.1, y2a) (fs.1, y2a)
              (vis (e.1, e.2.1, e.2.2) g) (g (.inl (.inl o))) hdiv hstep

end Flapjack
