import Flapjack.Pancake.Semantics.PanItree.Ltree

namespace Flapjack

open Flapjack.HolLList

theorem testDivBind1 {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (X : HolPtree width)
    (Y : PanItreePayload width → HolPtree width) :
    holDiv fs X → holDiv fs (holBind X Y) := by
  intro hd
  suffices key : ∀ (n : Nat) (fs : HolFst σ) (X : HolPtree width)
      (r : PanItreePayload width),
      holDiv fs X →
        holLtree (γ := PanItreePayload width) fs (holBind X Y) ≠ (tau^[n]) (ret r) from
    fun n r => key n fs X r hd
  intro n
  induction n with
  | zero =>
      intro fs X r hd hr
      rcases itree_cases X with ⟨r', rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
      · rw [holBind_ret] at hr
        have h0 := hd 0 r'
        rw [holLtreeRet] at h0
        exact h0 rfl
      · rw [holBind_tau, holLtreeTau] at hr
        exact itree_distinct.1 r _ hr.symm
      · rw [holBind_vis] at hr
        cases hm : fs.1 e.1 fs.2 e.2.1 e.2.2 with
        | ret fs2 ws' =>
            by_cases hlen : e.2.2.length = ws'.length
            · have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
              simp only [hm] at h1
              rw [if_pos hlen] at h1
              rw [h1] at hr
              exact itree_distinct.1 r _ hr.symm
            · have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
              simp only [hm] at h1
              rw [if_neg hlen] at h1
              rw [h1] at hr
              exact itree_distinct.1 r _ hr.symm
        | final o =>
            have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
            simp only [hm] at h1
            rw [h1] at hr
            exact itree_distinct.1 r _ hr.symm
  | succ n ih =>
      intro fs X r hd hr
      rw [Function.iterate_succ_apply'] at hr
      rcases itree_cases X with ⟨r', rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
      · rw [holBind_ret] at hr
        have h0 := hd 0 r'
        rw [holLtreeRet] at h0
        exact h0 rfl
      · rw [holBind_tau, holLtreeTau] at hr
        have hcont : holLtree (γ := PanItreePayload width) fs (holBind u Y) =
            (tau^[n]) (ret r) := (itree_11.2.1 _ _).mp hr
        exact ih fs u r ((holDivTau fs u).mp hd) hcont
      · rw [holBind_vis] at hr
        cases hm : fs.1 e.1 fs.2 e.2.1 e.2.2 with
        | ret fs2 ws' =>
            by_cases hlen : e.2.2.length = ws'.length
            · have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
              simp only [hm] at h1
              rw [if_pos hlen] at h1
              rw [h1] at hr
              have hcont : holLtree (γ := PanItreePayload width) (fs.1, fs2)
                  (holBind (g (.inl (.inr ws'))) Y) = (tau^[n]) (ret r) :=
                (itree_11.2.1 _ _).mp hr
              have hvisg : holLtree (γ := PanItreePayload width) fs
                  (vis (e.1, e.2.1, e.2.2) g) =
                  tau (holLtree (γ := PanItreePayload width) (fs.1, fs2)
                    (g (.inl (.inr ws')))) := by
                have h2 := holLtreeVis fs e.1 e.2.1 e.2.2 g
                simp only [hm] at h2
                rw [if_pos hlen] at h2
                exact h2
              have hdiv2 := holDivTauStep fs (fs.1, fs2) (vis (e.1, e.2.1, e.2.2) g)
                (g (.inl (.inr ws'))) hd hvisg
              exact ih (fs.1, fs2) (g (.inl (.inr ws'))) r hdiv2 hcont
            · have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
              simp only [hm] at h1
              rw [if_neg hlen] at h1
              rw [h1] at hr
              have hcont : holLtree (γ := PanItreePayload width) fs
                  (holBind (g (.inl (.inl .failed))) Y) = (tau^[n]) (ret r) :=
                (itree_11.2.1 _ _).mp hr
              have hvisg : holLtree (γ := PanItreePayload width) fs
                  (vis (e.1, e.2.1, e.2.2) g) =
                  tau (holLtree (γ := PanItreePayload width) fs
                    (g (.inl (.inl .failed)))) := by
                have h2 := holLtreeVis fs e.1 e.2.1 e.2.2 g
                simp only [hm] at h2
                rw [if_neg hlen] at h2
                exact h2
              have hdiv2 := holDivTauStep fs fs (vis (e.1, e.2.1, e.2.2) g)
                (g (.inl (.inl .failed))) hd hvisg
              exact ih fs (g (.inl (.inl .failed))) r hdiv2 hcont
        | final o =>
            have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
            simp only [hm] at h1
            rw [h1] at hr
            have hcont : holLtree (γ := PanItreePayload width) fs
                (holBind (g (.inl (.inl o))) Y) = (tau^[n]) (ret r) :=
              (itree_11.2.1 _ _).mp hr
            have hvisg : holLtree (γ := PanItreePayload width) fs
                (vis (e.1, e.2.1, e.2.2) g) =
                tau (holLtree (γ := PanItreePayload width) fs
                  (g (.inl (.inl o)))) := by
              have h2 := holLtreeVis fs e.1 e.2.1 e.2.2 g
              simp only [hm] at h2
              exact h2
            have hdiv2 := holDivTauStep fs fs (vis (e.1, e.2.1, e.2.2) g)
              (g (.inl (.inl o))) hd hvisg
            exact ih fs (g (.inl (.inl o))) r hdiv2 hcont

theorem testLtreeDivBind {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (X : HolPtree width)
    (k : PanItreePayload width → HolPtree width) :
    holDiv fs X →
      holLtree (γ := PanItreePayload width) fs (holBind X k) =
        holLtree (γ := PanItreePayload width) fs X := by
  intro hd
  have h1 := (holDivEqLtreeSpin fs X).mp hd
  have h2 := (holDivEqLtreeSpin fs (holBind X k)).mp (testDivBind1 fs X k hd)
  exact h2.trans h1.symm

end Flapjack
