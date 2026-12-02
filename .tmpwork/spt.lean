import Flapjack.Misc.Sptree
namespace Flapjack

theorem sptIsEmpty_eq_test {α : Type} (t : Spt α) : sptIsEmpty t = true ↔ t = .ln := by
  cases t <;> simp [sptIsEmpty]

private theorem sptDomain_eq_false {α : Type} (t : Spt α) :
    (sptDomain t = fun _ => False) ↔ ∀ k, sptLookup k t = none := by
  simp [sptDomain, funext_iff, Option.isSome_iff_exists]
  constructor
  · intro h k
    cases hk : sptLookup k t with
    | none => rfl
    | some v => exact absurd hk (h k v)
  · intro h x v hv
    rw [h x] at hv
    exact absurd hv (by simp)

private theorem sptWf_mkBN {α : Type} (x y : Spt α) (hx : sptWf x = true) (hy : sptWf y = true) :
    sptWf (sptMkBN x y) = true := by
  cases x <;> cases y <;> simp_all [sptMkBN, sptWf, sptIsEmpty]

private theorem sptWf_mkBS {α : Type} (x : Spt α) (v : α) (y : Spt α)
    (hx : sptWf x = true) (hy : sptWf y = true) :
    sptWf (sptMkBS x v y) = true := by
  cases x <;> cases y <;> simp_all [sptMkBS, sptWf, sptIsEmpty]

theorem sptWf_sptInter_test {α β : Type} (left : Spt α) (right : Spt β) :
    sptWf (sptInter left right) = true := by
  induction left generalizing right with
  | ln => cases right <;> simp [sptInter]
  | ls v =>
      cases right with
      | ln => simp [sptInter]
      | ls _ => simp [sptInter, sptWf]
      | bn _ _ => simp [sptInter]
      | bs _ _ _ => simp [sptInter, sptWf]
  | bn l r ihl ihr =>
      cases right with
      | ln => simp [sptInter]
      | ls _ => simp [sptInter]
      | bn l' r' => simp [sptInter, sptWf_mkBN _ _ (ihl l') (ihr r')]
      | bs l' _ r' => simp [sptInter, sptWf_mkBN _ _ (ihl l') (ihr r')]
  | bs l v r ihl ihr =>
      cases right with
      | ln => simp [sptInter]
      | ls _ => simp [sptInter, sptWf]
      | bn l' r' => simp [sptInter, sptWf_mkBN _ _ (ihl l') (ihr r')]
      | bs l' _ r' => simp [sptInter, sptWf_mkBS _ _ _ (ihl l') (ihr r')]

private theorem sptLookup_bn_left {α : Type} (l r : Spt α) (j : Nat) :
    sptLookup (2 * j + 2) (.bn l r) = sptLookup j l := by
  rw [sptLookup]
  have h0 : 2 * j + 2 ≠ 0 := by omega
  have he : (2 * j + 2) % 2 = 0 := by omega
  rw [if_neg h0, if_pos he]
  congr 1
  omega

private theorem sptLookup_bn_right {α : Type} (l r : Spt α) (j : Nat) :
    sptLookup (2 * j + 1) (.bn l r) = sptLookup j r := by
  rw [sptLookup]
  have h0 : 2 * j + 1 ≠ 0 := by omega
  have he : (2 * j + 1) % 2 ≠ 0 := by omega
  rw [if_neg h0, if_neg he]
  congr 1
  omega

private theorem sptWf_ln_iff_lookup_none {α : Type} (t : Spt α) (h : sptWf t = true) :
    t = .ln ↔ ∀ k, sptLookup k t = none := by
  induction t with
  | ln =>
      simp [sptLookup]
  | ls v =>
      constructor
      · intro he
        simp at he
      · intro hall
        have h0 := hall 0
        simp [sptLookup] at h0
  | bn l r ihl ihr =>
      constructor
      · intro he
        simp at he
      · intro hall
        simp [sptWf] at h
        obtain ⟨⟨hwl, hwr⟩, hl | hr⟩ := h
        · have hne : l ≠ .ln := by
            intro he
            rw [(sptIsEmpty_eq_test l).mpr he] at hl
            simp at hl
          have hnot : ¬∀ k, sptLookup k l = none := fun hall => hne ((ihl hwl).mpr hall)
          have hex : ∃ j, sptLookup j l ≠ none := Classical.not_forall.mp hnot
          obtain ⟨j, hj⟩ := hex
          have hk := hall (2 * j + 2)
          rw [sptLookup_bn_left] at hk
          exact absurd hk hj
        · have hne : r ≠ .ln := by
            intro he
            rw [(sptIsEmpty_eq_test r).mpr he] at hr
            simp at hr
          have hnot : ¬∀ k, sptLookup k r = none := fun hall => hne ((ihr hwr).mpr hall)
          have hex : ∃ j, sptLookup j r ≠ none := Classical.not_forall.mp hnot
          obtain ⟨j, hj⟩ := hex
          have hk := hall (2 * j + 1)
          rw [sptLookup_bn_right] at hk
          exact absurd hk hj
  | bs l v r _ _ =>
      constructor
      · intro he
        simp at he
      · intro hall
        have h0 := hall 0
        simp [sptLookup] at h0

theorem sptDomain_empty_test {α : Type} (t : Spt α) (h : sptWf t = true) :
    (t = .ln ↔ sptDomain t = fun _ => False) := by
  rw [sptDomain_eq_false]
  exact sptWf_ln_iff_lookup_none t h

end Flapjack
