module

public import Flapjack.Misc.Sptree.SizeDomain
public import Flapjack.Misc.Sptree.ToAList
public import Flapjack.Misc.Sptree.Subspt

@[expose] public section

/-!
Size and domain laws of sparse-tree difference, from
`hol4/src/finite_maps/sptreeScript.sml`.
-/
namespace Flapjack

/-- Flapjack infrastructure: `isEmpty` is `true` only on `LN` (HOL's
    `isEmpty t = (t = LN)`). -/
private theorem eq_ln_of_isEmpty {α : Type} {t : Spt α}
    (empty : sptIsEmpty t = true) : t = (.ln : Spt α) := by
  cases t with
  | ln => rfl
  | ls value => simp [sptIsEmpty] at empty
  | bn left right => simp [sptIsEmpty] at empty
  | bs left value right => simp [sptIsEmpty] at empty

/-- Exact HOL `difference_sub` (`sptreeScript.sml:1918-1923`): an empty
    difference means the first domain is contained in the second. The capture
    types the subtrahend with its own payload type and states emptiness as
    `isEmpty`, so the port keeps both. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "difference_sub"]
theorem sptDifferenceSub {α β : Type} (a : Spt α) (b : Spt β)
    (empty : sptIsEmpty (sptDifference a b) = true) :
    Set.Subset (Set.ofPred (sptDomain a)) (Set.ofPred (sptDomain b)) := by
  have nothing : sptDifference a b = (.ln : Spt α) := eq_ln_of_isEmpty empty
  intro k inside
  by_contra outside
  have pointwise : sptDomain (sptDifference a b) k = False := by
    rw [nothing, sptDomain_def.1]
    rfl
  rw [sptDomainDifference] at pointwise
  beta_reduce at pointwise
  have both : sptDomain a k ∧ ¬ sptDomain b k := ⟨inside, outside⟩
  rw [pointwise] at both
  exact both

/-- Exact HOL `IMP_size_LESS_size` (`sptreeScript.sml:1981-1995`): a proper
    sub-map stores strictly fewer values. HOL rewrites with `size_domain` and
    argues over `domain_difference`; the port uses the tagged size/domain law
    and cardinality of a proper subset. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "IMP_size_LESS_size"]
theorem sptSizeLtOfSubspt {α : Type} (x y : Spt α)
    (facts : sptSubspt x y ∧ sptDomain x ≠ sptDomain y) :
    sptSize x < sptSize y := by
  obtain ⟨subspt, distinct⟩ := facts
  have forward : Set.Subset (Set.ofPred (sptDomain x)) (Set.ofPred (sptDomain y)) := by
    intro k inside
    exact (subspt k inside).1
  rw [sptSize_domain x, sptSize_domain y]
  apply Set.ncard_lt_ncard
  · refine ⟨forward, ?_⟩
    intro reverse
    exact distinct (Set.ofPred.inj (Set.Subset.antisymm forward reverse))
  · exact sptDomain_finite y

/-- Exact HOL `size_diff_less` (`sptreeScript.sml:2000-...`): shrinking the
    subtrahend to a smaller domain strictly shrinks the difference. HOL reduces
    it to `IMP_size_LESS_size`; the port compares the two difference domains
    directly, through the tagged `domain_difference` rendering. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "size_diff_less"]
theorem sptSizeDiffLt {α β γ : Type} (x : Spt α) (y : Spt β) (z : Spt γ) (t : Nat)
    (facts : Set.Subset (Set.ofPred (sptDomain z)) (Set.ofPred (sptDomain y)) ∧ sptMem t y ∧
      ¬ sptMem t z ∧ sptMem t x) :
    sptSize (sptDifference x y) < sptSize (sptDifference x z) := by
  obtain ⟨subsets, inY, notZ, inX⟩ := facts
  rw [sptSize_domain, sptSize_domain]
  apply Set.ncard_lt_ncard
  · refine ⟨?_, ?_⟩
    · intro k inside
      have left := congrFun (sptDomainDifference x y) k
      have right := congrFun (sptDomainDifference x z) k
      beta_reduce at left right
      have inside' : sptDomain (sptDifference x y) k := inside
      rw [left] at inside'
      show sptDomain (sptDifference x z) k
      rw [right]
      exact ⟨inside'.1, fun held => inside'.2 (subsets held)⟩
    · intro reverse
      have atZ : sptDomain (sptDifference x z) t := by
        have pointwise := congrFun (sptDomainDifference x z) t
        beta_reduce at pointwise
        rw [pointwise]
        exact ⟨inX, notZ⟩
      have atY : sptDomain (sptDifference x y) t := reverse atZ
      have pointwise := congrFun (sptDomainDifference x y) t
      beta_reduce at pointwise
      rw [pointwise] at atY
      exact atY.2 inY
  · exact sptDomain_finite _

end Flapjack
