module

public import Flapjack.Misc.BalancedMap.FilterCorrect
public import Flapjack.FiniteMap.FmergeWithKey

@[expose] public section

/-!
# Balanced-map `hedgeUnion` and `union` correctness

Ports `bounded_all_def`, `Theorem hedgeUnion_thm`, `Theorem union_thm`,
`Theorem lookup_union` and their local proof lemmas from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:2554-2879`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison
open Flapjack.HolFiniteMapExact

/-- HOL `bounded_all_def`: every nonempty root lies inside the bounds,
    recursively on both subtrees. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "bounded_all_def"]
def boundedAll {κ ν : Type} (cmp : κ → κ → Ordering) (lo hi : Option κ) :
    Map κ ν → Prop
  | .tip => True
  | .bin _ k _ l r =>
      k ∈ restrictSet cmp lo hi ∧ boundedAll cmp lo hi l ∧ boundedAll cmp lo hi r

private theorem cmpEqLt {κ : Type} {cmp : κ → κ → Ordering} (hgood : goodCmp cmp)
    {x y z : κ} (h1 : cmp x y = .eq) (h2 : cmp y z = .lt) : cmp x z = .lt :=
  hgood.2.2.2.1 x y z ⟨h1, h2⟩

private theorem cmpLtLt {κ : Type} {cmp : κ → κ → Ordering} (hgood : goodCmp cmp)
    {x y z : κ} (h1 : cmp x y = .lt) (h2 : cmp y z = .lt) : cmp x z = .lt :=
  hgood.2.2.2.2.2.2 x y z ⟨h1, h2⟩

private theorem keySet_not_mem_image_upper {κ : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (lo : Option κ) (kx : κ) :
    keySet cmp kx ∉ Set.image (keySet cmp) (restrictSet cmp lo (some kx)) := by
  intro hmem
  rcases (Set.mem_image _ _ _).mp hmem with ⟨y, hy, hyK⟩
  have hykx : cmp y kx = .lt := by
    have h := hy
    simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at h
    exact h.2
  have hEq : cmp y kx = .eq := (keySetEq cmp y kx hgood).mp hyK
  cases hEq.symm.trans hykx

private theorem keySet_not_mem_image_lower {κ : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (hi : Option κ) (kx : κ) :
    keySet cmp kx ∉ Set.image (keySet cmp) (restrictSet cmp (some kx) hi) := by
  intro hmem
  rcases (Set.mem_image _ _ _).mp hmem with ⟨y, hy, hyK⟩
  have hkxy : cmp kx y = .lt := by
    have h := hy
    simp only [restrictSet, Set.mem_ofPred_eq, optionCmp] at h
    exact h.1
  have hEq : cmp y kx = .eq := (keySetEq cmp y kx hgood).mp hyK
  have hkxyEq : cmp kx y = .eq := hgood.2.1 y kx hEq
  cases hkxyEq.symm.trans hkxy

private theorem image_restrictSet_inter_empty {κ : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (blo bhi : Option κ) (kx : κ) :
    ∀ q, q ∈ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) →
      q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) → False := by
  intro q h1 h2
  rcases (Set.mem_image _ _ _).mp h1 with ⟨x, hx, rfl⟩
  rcases (Set.mem_image _ _ _).mp h2 with ⟨y, hy, hyx⟩
  have hxkx : cmp x kx = .lt := by
    have h := hx
    simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at h
    exact h.2
  have hkxy : cmp kx y = .lt := by
    have h := hy
    simp only [restrictSet, Set.mem_ofPred_eq, optionCmp] at h
    exact h.1
  have hyxEq : cmp y x = .eq := (keySetEq cmp y x hgood).mp hyx
  have hykx : cmp y kx = .lt := cmpEqLt hgood hyxEq hxkx
  have hykxGt : cmp y kx = .gt := (hgood.2.2.1 y kx).mpr hkxy
  cases hykx.symm.trans hykxGt

private theorem mem_image_restrictSet_iff {κ : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) (lo hi : Option κ) (y : κ) :
    keySet cmp y ∈ Set.image (keySet cmp) (restrictSet cmp lo hi) ↔
      y ∈ restrictSet cmp lo hi := by
  constructor
  · intro hmem
    rcases (Set.mem_image _ _ _).mp hmem with ⟨z, hz, hzy⟩
    exact mem_restrictSet_of_keySet_eq cmp hgood lo hi hz hzy
  · intro hy
    exact Set.mem_image_of_mem (keySet cmp) hy

private theorem mem_restrictSet_side {κ : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) (lo hi : Option κ) {x y : κ}
    (hy : y ∈ restrictSet cmp lo hi) (hne : keySet cmp y ≠ keySet cmp x) :
    y ∈ restrictSet cmp lo (some x) ∨
      y ∈ restrictSet cmp (some x) hi := by
  cases hc : cmp y x with
  | lt =>
      left
      simp only [restrictSet, Set.mem_ofPred_eq] at hy ⊢
      exact ⟨hy.1, by simp [optionCmp2, hc]⟩
  | gt =>
      right
      have hxy : cmp x y = .lt := (hgood.2.2.1 y x).mp hc
      simp only [restrictSet, Set.mem_ofPred_eq] at hy ⊢
      exact ⟨by simp [optionCmp, hxy], hy.2⟩
  | eq =>
      exact absurd ((keySetEq cmp y x hgood).mpr hc) hne

private theorem restrictSet_left_bound_equiv {κ : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (lo hi : Option κ) {x y : κ}
    (hx : x ∈ restrictSet cmp lo hi) (hyx : cmp y x = .lt) :
    y ∈ restrictSet cmp lo (some x) ↔ y ∈ restrictSet cmp lo hi := by
  constructor
  · intro hy
    simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at hy ⊢
    refine ⟨hy.1, ?_⟩
    cases hi with
    | none => rfl
    | some b =>
        have hxb : cmp x b = .lt := by
          have h := hx
          simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at h
          exact h.2
        have hyb : cmp y b = .lt := cmpLtLt hgood hyx hxb
        simp [hyb]
  · intro hy
    simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at hy ⊢
    exact ⟨hy.1, hyx⟩

private theorem restrictSet_right_bound_equiv {κ : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (lo hi : Option κ) {x y : κ}
    (hx : x ∈ restrictSet cmp lo hi) (hxy : cmp x y = .lt) :
    y ∈ restrictSet cmp (some x) hi ↔ y ∈ restrictSet cmp lo hi := by
  constructor
  · intro hy
    simp only [restrictSet, Set.mem_ofPred_eq, optionCmp, optionCmp2] at hy ⊢
    refine ⟨?_, hy.2⟩
    cases lo with
    | none => rfl
    | some a =>
        have hax : cmp a x = .lt := by
          have h := hx
          simp only [restrictSet, Set.mem_ofPred_eq, optionCmp] at h
          exact h.1
        have hay : cmp a y = .lt := cmpLtLt hgood hax hxy
        simp [hay]
  · intro hy
    simp only [restrictSet, Set.mem_ofPred_eq, optionCmp, optionCmp2] at hy ⊢
    exact ⟨hxy, hy.2⟩

private theorem restrictSet_left_subset_of_mem {κ : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (lo hi : Option κ) {x y : κ}
    (hx : x ∈ restrictSet cmp lo hi) (hy : y ∈ restrictSet cmp lo (some x)) :
    y ∈ restrictSet cmp lo hi :=
  (restrictSet_left_bound_equiv cmp hgood lo hi hx
    (by
      have h := hy
      simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at h
      exact h.2)).mp hy

private theorem restrictSet_right_subset_of_mem {κ : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (lo hi : Option κ) {x y : κ}
    (hx : x ∈ restrictSet cmp lo hi) (hy : y ∈ restrictSet cmp (some x) hi) :
    y ∈ restrictSet cmp lo hi :=
  (restrictSet_right_bound_equiv cmp hgood lo hi hx
    (by
      have h := hy
      simp only [restrictSet, Set.mem_ofPred_eq, optionCmp] at h
      exact h.1)).mp hy

/-- HOL `bounded_all_shrink1`: bounding a tree by `kx` from above
shrinks its bounds. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "bounded_all_shrink1"]
theorem boundedAll_shrink1 {κ ν : Type}
    (t : Map κ ν) (blo bhi : Option κ) (cmp : κ → κ → Ordering) (kx : κ)
    (premise : goodCmp cmp ∧ boundedAll cmp blo bhi t ∧
      keyOrdered cmp kx t .gt) :
    boundedAll cmp blo (some kx) t := by
  rcases premise with ⟨hgood, hbounded, horder⟩
  revert hbounded horder
  induction t with
  | tip =>
      intro _ _
      exact trivial
  | bin s k v l r ihl ihr =>
      intro hbounded horder
      simp only [boundedAll] at hbounded ⊢
      obtain ⟨hroot, hbl, hbr⟩ := hbounded
      obtain ⟨hkorder, hlo, hro⟩ := horder
      refine ⟨?_, ihl hbl hlo, ihr hbr hro⟩
      simp only [restrictSet, Set.mem_ofPred_eq, optionCmp, optionCmp2] at hroot ⊢
      refine ⟨hroot.1, ?_⟩
      have hgt : cmp kx k = .gt := hkorder
      exact (hgood.2.2.1 kx k).mp hgt

/-- HOL `bounded_all_shrink2`: bounding a tree by `kx` from below
shrinks its bounds. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "bounded_all_shrink2"]
theorem boundedAll_shrink2 {κ ν : Type}
    (t : Map κ ν) (blo bhi : Option κ) (cmp : κ → κ → Ordering) (kx : κ)
    (premise : goodCmp cmp ∧ boundedAll cmp blo bhi t ∧
      keyOrdered cmp kx t .lt) :
    boundedAll cmp (some kx) bhi t := by
  rcases premise with ⟨_hgood, hbounded, horder⟩
  revert hbounded horder
  induction t with
  | tip =>
      intro _ _
      exact trivial
  | bin s k v l r ihl ihr =>
      intro hbounded horder
      simp only [boundedAll] at hbounded ⊢
      obtain ⟨hroot, hbl, hbr⟩ := hbounded
      obtain ⟨hkorder, hlo, hro⟩ := horder
      refine ⟨?_, ihl hbl hlo, ihr hbr hro⟩
      simp only [restrictSet, Set.mem_ofPred_eq, optionCmp, optionCmp2] at hroot ⊢
      exact ⟨hkorder, hroot.2⟩

/-- HOL `bounded_all_NONE`: the empty bounds accept every tree. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "bounded_all_NONE"]
theorem boundedAll_none {κ ν : Type} (cmp : κ → κ → Ordering)
    (t : Map κ ν) : boundedAll cmp none none t := by
  induction t with
  | tip => exact trivial
  | bin s k v l r ihl ihr =>
      simp [boundedAll, restrictSet, optionCmp, optionCmp2, ihl, ihr]

private theorem boundedRoot_none_none {κ ν : Type} (cmp : κ → κ → Ordering)
    (t : Map κ ν) : boundedRoot cmp none none t := by
  intro s k v l r _hbin
  simp [restrictSet, optionCmp, optionCmp2]

/-- HOL `bounded_restrict_id`: restricting a bounded tree's semantic map to
its own bounds leaves the map unchanged.
Length note: HOL is 13 lines (2681-2693). Lean is 29 lines (about 2.2x,
disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "bounded_restrict_id"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap,
      Flapjack.Misc.BalancedMap.restrictDomain])]
theorem boundedRestrictId {κ ν : Type} (t : Map κ ν)
    (cmp : κ → κ → Ordering) (blo bhi : Option κ)
    (premise : goodCmp cmp ∧ boundedAll cmp blo bhi t) :
    restrictDomain cmp blo bhi (toFmap cmp t) = toFmap cmp t := by
  rcases premise with ⟨hgood, hbounded⟩
  revert hbounded
  induction t with
  | tip =>
      intro _
      simp [toFmap, restrictDomain_empty]
  | bin s k v l r ihl ihr =>
      intro hbounded
      simp only [boundedAll] at hbounded
      obtain ⟨hroot, hbl, hbr⟩ := hbounded
      have hmap : toFmap cmp (.bin s k v l r) =
          ((toFmap cmp l).union (toFmap cmp r)).updateEq (keySet cmp k, v) := by
        simp [toFmap]
      rw [hmap, restrictDomain_update cmp hgood blo bhi _ k v,
        ite_eq_left hroot, restrictDomain_union cmp blo bhi _ _,
        ihl hbl, ihr hbr]

/-- Canonical-map witness for the first `restrict_domain_partition` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_restrictDomain_partition_t1 {κ ν : Type}
    (t1 : HolFiniteMapExact (Set κ) ν) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup t1) t1.finiteSupport = t1 := by
  cases t1
  rfl

/-- Canonical-map witness for the second `restrict_domain_partition` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_restrictDomain_partition_t2 {κ ν : Type}
    (t2 : HolFiniteMapExact (Set κ) ν) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup t2) t2.finiteSupport = t2 := by
  cases t2
  rfl

/-- HOL `restrict_domain_partition`: splitting the restricted union at a
middle key gives the two side restrictions.
Length note: HOL is 24 lines (2554-2577). Lean is 141 lines including the
two parameter witnesses (about 5.9x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "restrict_domain_partition"
  (fmap_as_finite_support_parameters := [t1, t2])]
theorem restrictDomain_partition {κ ν : Type}
    (cmp : κ → κ → Ordering) (x : κ) (lo hi : Option κ)
    (t1 : HolFiniteMapExact (Set κ) ν) (t2 : HolFiniteMapExact (Set κ) ν)
    (premise : goodCmp cmp ∧ x ∈ restrictSet cmp lo hi ∧
      (restrictDomain cmp lo (some x) t2).submap t1 ∧
      (restrictDomain cmp (some x) hi t1).submap t2 ∧
      keySet cmp x ∉ t1.domain ∧ keySet cmp x ∉ t2.domain) :
    (restrictDomain cmp lo hi t1).union (restrictDomain cmp lo hi t2) =
      (restrictDomain cmp lo (some x) t1).union
        (restrictDomain cmp (some x) hi t2) := by
  rcases premise with ⟨hgood, hx, hsub1, hsub2, hnot1, hnot2⟩
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [HolFiniteMapExact.lookup_union, HolFiniteMapExact.lookup_union]
  rw [restrictDomain_lookup, restrictDomain_lookup,
    restrictDomain_lookup, restrictDomain_lookup]
  by_cases hqK : q = keySet cmp x
  · subst hqK
    have hnone1 : t1.lookup (keySet cmp x) = none := by
      by_contra hne
      exact hnot1 (by simpa [HolFiniteMapExact.domain] using hne)
    have hnone2 : t2.lookup (keySet cmp x) = none := by
      by_contra hne
      exact hnot2 (by simpa [HolFiniteMapExact.domain] using hne)
    have hupper : keySet cmp x ∉
        Set.image (keySet cmp) (restrictSet cmp lo (some x)) :=
      keySet_not_mem_image_upper cmp hgood lo x
    have hlower : keySet cmp x ∉
        Set.image (keySet cmp) (restrictSet cmp (some x) hi) :=
      keySet_not_mem_image_lower cmp hgood hi x
    by_cases hmem : keySet cmp x ∈
        Set.image (keySet cmp) (restrictSet cmp lo hi)
    · simp only [hmem, hupper, hlower, ite_true, ite_false, hnone1, hnone2]
    · simp only [hmem, hupper, hlower, ite_false]
  · by_cases hqR3 : q ∈ Set.image (keySet cmp) (restrictSet cmp lo hi)
    · obtain ⟨y, hy, hyq⟩ := (Set.mem_image _ _ _).mp hqR3
      have hside : y ∈ restrictSet cmp lo (some x) ∨
          y ∈ restrictSet cmp (some x) hi := by
        apply mem_restrictSet_side cmp hgood lo hi hy
        intro hkeys
        apply hqK
        rw [← hyq, hkeys]
      have hqR1 : q ∈ Set.image (keySet cmp) (restrictSet cmp lo (some x)) ↔
          y ∈ restrictSet cmp lo (some x) := by
        rw [← hyq]
        exact mem_image_restrictSet_iff cmp hgood lo (some x) y
      have hqR2 : q ∈ Set.image (keySet cmp) (restrictSet cmp (some x) hi) ↔
          y ∈ restrictSet cmp (some x) hi := by
        rw [← hyq]
        exact mem_image_restrictSet_iff cmp hgood (some x) hi y
      rcases hside with hleft | hright
      · have h1 : q ∈ Set.image (keySet cmp) (restrictSet cmp lo (some x)) :=
          hqR1.mpr hleft
        have h2 : q ∉ Set.image (keySet cmp) (restrictSet cmp (some x) hi) := by
          intro hmem
          exact image_restrictSet_inter_empty cmp hgood lo hi x q h1 hmem
        simp only [hqR3, h1, h2, ite_true, ite_false]
        cases ht1 : t1.lookup q with
        | some v => rfl
        | none =>
            have ht2none : t2.lookup q = none := by
              cases ht2 : t2.lookup q with
              | none => rfl
              | some w =>
                  have hres : (restrictDomain cmp lo (some x) t2).lookup q =
                      some w := by
                    rw [restrictDomain_lookup, ite_eq_left h1, ht2]
                  have ht1w : t1.lookup q = some w := hsub1 q w hres
                  rw [ht1] at ht1w
                  cases ht1w
            rw [ht2none]
      · have h1 : q ∉ Set.image (keySet cmp) (restrictSet cmp lo (some x)) := by
          intro hmem
          exact image_restrictSet_inter_empty cmp hgood lo hi x q hmem
            (hqR2.mpr hright)
        have h2 : q ∈ Set.image (keySet cmp) (restrictSet cmp (some x) hi) :=
          hqR2.mpr hright
        simp only [hqR3, h1, h2, ite_true, ite_false]
        cases ht2 : t2.lookup q with
        | none =>
            have ht1none : t1.lookup q = none := by
              cases ht1 : t1.lookup q with
              | none => rfl
              | some v =>
                  have hres : (restrictDomain cmp (some x) hi t1).lookup q =
                      some v := by
                    rw [restrictDomain_lookup, ite_eq_left h2, ht1]
                  have ht2v := hsub2 q v hres
                  rw [ht2] at ht2v
                  cases ht2v
            rw [ht1none]
        | some w =>
            cases ht1 : t1.lookup q with
            | none => rfl
            | some v =>
                have hres : (restrictDomain cmp (some x) hi t1).lookup q =
                    some v := by
                  rw [restrictDomain_lookup, ite_eq_left h2, ht1]
                have ht2v : t2.lookup q = some v := hsub2 q v hres
                rw [ht2] at ht2v
                have hwv : w = v := Option.some.inj ht2v
                subst hwv
                rfl
    · have hsubset1 : Set.image (keySet cmp) (restrictSet cmp lo (some x)) ⊆
          Set.image (keySet cmp) (restrictSet cmp lo hi) := by
        intro r hr
        rcases (Set.mem_image _ _ _).mp hr with ⟨y, hy, rfl⟩
        exact Set.mem_image_of_mem (keySet cmp)
          (restrictSet_left_subset_of_mem cmp hgood lo hi hx hy)
      have hsubset2 : Set.image (keySet cmp) (restrictSet cmp (some x) hi) ⊆
          Set.image (keySet cmp) (restrictSet cmp lo hi) := by
        intro r hr
        rcases (Set.mem_image _ _ _).mp hr with ⟨y, hy, rfl⟩
        exact Set.mem_image_of_mem (keySet cmp)
          (restrictSet_right_subset_of_mem cmp hgood lo hi hx hy)
      have h1 : q ∉ Set.image (keySet cmp) (restrictSet cmp lo (some x)) :=
        fun h => hqR3 (hsubset1 h)
      have h2 : q ∉ Set.image (keySet cmp) (restrictSet cmp (some x) hi) :=
        fun h => hqR3 (hsubset2 h)
      simp only [hqR3, h1, h2, ite_false]

/-- Canonical-map witness for the `restrict_domain_empty` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_restrictDomain_restrictDomain_empty_t
    {κ ν : Type} (t : HolFiniteMapExact (Set κ) ν) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup t) t.finiteSupport = t := by
  cases t
  rfl

/-- HOL `restrict_domain_empty`: the two side restrictions around a key
compose to the empty map.
Length note: HOL is 12 lines (2695-2706). Lean is 42 lines including the
parameter witness (about 3.5x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "restrict_domain_empty"
  (fmap_as_finite_support_parameters := [t])]
theorem restrictDomain_restrictDomain_empty {κ ν : Type}
    (cmp : κ → κ → Ordering) (blo : Option κ) (kx : κ) (bhi : Option κ)
    (t : HolFiniteMapExact (Set κ) ν) (hgood : goodCmp cmp) :
    restrictDomain cmp blo (some kx) (restrictDomain cmp (some kx) bhi t) =
      HolFiniteMapExact.empty ∧
    restrictDomain cmp (some kx) bhi (restrictDomain cmp blo (some kx) t) =
      HolFiniteMapExact.empty := by
  constructor
  · apply HolFiniteMapExact.ext_lookup
    intro q
    rw [restrictDomain_lookup, restrictDomain_lookup,
      HolFiniteMapExact.lookup_empty]
    by_cases h1 : q ∈ Set.image (keySet cmp) (restrictSet cmp blo (some kx))
    · have h2 : q ∉ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) := by
        intro h2
        exact image_restrictSet_inter_empty cmp hgood blo bhi kx q h1 h2
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]
  · apply HolFiniteMapExact.ext_lookup
    intro q
    rw [restrictDomain_lookup, restrictDomain_lookup,
      HolFiniteMapExact.lookup_empty]
    by_cases h2 : q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi)
    · have h1 : q ∉ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) := by
        intro h1
        exact image_restrictSet_inter_empty cmp hgood blo bhi kx q h1 h2
      rw [ite_eq_left h2, ite_eq_right h1]
    · rw [ite_eq_right h2]

/-- Canonical-map witness for the `restrict_domain_union_swap` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_restrictDomain_union_swap_a
    {κ ν : Type} (a : HolFiniteMapExact (Set κ) ν) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup a) a.finiteSupport = a := by
  cases a
  rfl

/-- HOL `restrict_domain_union_swap`: the side restrictions around a key
commute inside a left-biased union because their domains are disjoint. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "restrict_domain_union_swap"
  (fmap_as_finite_support_parameters := [a])]
theorem restrictDomain_union_swap {κ ν : Type}
    (cmp : κ → κ → Ordering) (a : HolFiniteMapExact (Set κ) ν)
    (blo : Option κ) (kx : κ) (r2 : Map κ ν) (bhi : Option κ)
    (t1' : Map κ ν) (hgood : goodCmp cmp) :
    (a.union (restrictDomain cmp blo (some kx) (toFmap cmp r2))).union
        (restrictDomain cmp (some kx) bhi (toFmap cmp t1')) =
      (a.union (restrictDomain cmp (some kx) bhi (toFmap cmp t1'))).union
        (restrictDomain cmp blo (some kx) (toFmap cmp r2)) := by
  let x := restrictDomain cmp blo (some kx) (toFmap cmp r2)
  let y := restrictDomain cmp (some kx) bhi (toFmap cmp t1')
  have hdisj : ∀ key, x.lookup key ≠ none → y.lookup key ≠ none → False := by
    intro q hx hy
    have hx' : (restrictDomain cmp blo (some kx) (toFmap cmp r2)).lookup q ≠ none := hx
    have hy' : (restrictDomain cmp (some kx) bhi (toFmap cmp t1')).lookup q ≠ none := hy
    have hxmem : q ∈ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) := by
      by_contra hnot
      rw [restrictDomain_lookup, ite_eq_right hnot] at hx'
      exact hx' rfl
    have hymem : q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) := by
      by_contra hnot
      rw [restrictDomain_lookup, ite_eq_right hnot] at hy'
      exact hy' rfl
    exact image_restrictSet_inter_empty cmp hgood blo bhi kx q hxmem hymem
  have hcomm := HolFiniteMapExact.union_comm x y hdisj
  have h1 := union_assoc a x y
  have h2 := union_assoc a y x
  rw [h1, h2, hcomm]

/-- HOL `restrict_domain_extend`: when the root lies in the active bounds,
restricting a child to the parent bounds equals restricting it to the child
side bounds.
Length note: HOL is 21 lines (2601-2621). Lean is 73 lines for the theorem
(about 3.5x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "restrict_domain_extend"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap,
      Flapjack.Misc.BalancedMap.restrictDomain])]
theorem restrictDomain_extend {κ ν : Type} (cmp : κ → κ → Ordering)
    (s : Nat) (kx : κ) (x : ν) (t1 t1' : Map κ ν)
    (blo bhi : Option κ)
    (premise : goodCmp cmp ∧ invariant cmp (.bin s kx x t1 t1') ∧
      kx ∈ restrictSet cmp blo bhi) :
    restrictDomain cmp blo (some kx) (toFmap cmp t1) =
      restrictDomain cmp blo bhi (toFmap cmp t1) ∧
    restrictDomain cmp (some kx) bhi (toFmap cmp t1') =
      restrictDomain cmp blo bhi (toFmap cmp t1') := by
  rcases premise with ⟨hgood, hinv, hkx⟩
  rcases hinv with ⟨_hs, hlo, hro, _hb, _hil, _hir⟩
  constructor
  · apply HolFiniteMapExact.ext_lookup
    intro q
    rw [restrictDomain_lookup, restrictDomain_lookup]
    by_cases hdef : (toFmap cmp t1).lookup q = none
    · simp [hdef]
    · obtain ⟨y, hyq⟩ := toFmapKeySet cmp q t1 hdef
      have hko := (keyOrderedToFmap cmp kx t1 .gt hgood).mp hlo q hdef
      have hcmpK : keySetCmp cmp kx (keySet cmp y) .gt := by
        rw [← hyq]
        exact hko
      have hky : cmp kx y = .gt := (keySetCmpThm cmp kx y .gt hgood).mp hcmpK
      have hylt : cmp y kx = .lt := (hgood.2.2.1 kx y).mp hky
      have hmemiff :
          q ∈ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) ↔
            q ∈ Set.image (keySet cmp) (restrictSet cmp blo bhi) := by
        rw [hyq]
        rw [mem_image_restrictSet_iff cmp hgood blo (some kx) y,
          mem_image_restrictSet_iff cmp hgood blo bhi y]
        exact restrictSet_left_bound_equiv cmp hgood blo bhi hkx hylt
      by_cases hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp blo bhi)
      · have hmemL := hmemiff.mpr hmem
        rw [ite_eq_left hmemL, ite_eq_left hmem]
      · have hmemL :
            q ∉ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) :=
          fun h => hmem (hmemiff.mp h)
        rw [ite_eq_right hmemL, ite_eq_right hmem]
  · apply HolFiniteMapExact.ext_lookup
    intro q
    rw [restrictDomain_lookup, restrictDomain_lookup]
    by_cases hdef : (toFmap cmp t1').lookup q = none
    · simp [hdef]
    · obtain ⟨y, hyq⟩ := toFmapKeySet cmp q t1' hdef
      have hko := (keyOrderedToFmap cmp kx t1' .lt hgood).mp hro q hdef
      have hcmpK : keySetCmp cmp kx (keySet cmp y) .lt := by
        rw [← hyq]
        exact hko
      have hky : cmp kx y = .lt := (keySetCmpThm cmp kx y .lt hgood).mp hcmpK
      have hmemiff :
          q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) ↔
            q ∈ Set.image (keySet cmp) (restrictSet cmp blo bhi) := by
        rw [hyq]
        rw [mem_image_restrictSet_iff cmp hgood (some kx) bhi y,
          mem_image_restrictSet_iff cmp hgood blo bhi y]
        exact restrictSet_right_bound_equiv cmp hgood blo bhi hkx hky
      by_cases hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp blo bhi)
      · have hmemR := hmemiff.mpr hmem
        rw [ite_eq_left hmemR, ite_eq_left hmem]
      · have hmemR :
            q ∉ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) :=
          fun h => hmem (hmemiff.mp h)
        rw [ite_eq_right hmemR, ite_eq_right hmem]

private theorem restrictDomain_upper_none_eq_some {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (lo : Option κ) (kx : κ)
    (tree : Map κ ν) (horder : keyOrdered cmp kx tree .gt) :
    restrictDomain cmp lo none (toFmap cmp tree) =
      restrictDomain cmp lo (some kx) (toFmap cmp tree) := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup, restrictDomain_lookup]
  by_cases hdef : (toFmap cmp tree).lookup q = none
  · simp [hdef]
  · obtain ⟨y, hyq⟩ := toFmapKeySet cmp q tree hdef
    have hko := (keyOrderedToFmap cmp kx tree .gt hgood).mp horder q hdef
    have hcmpK : keySetCmp cmp kx (keySet cmp y) .gt := by
      rw [← hyq]
      exact hko
    have hky : cmp kx y = .gt := (keySetCmpThm cmp kx y .gt hgood).mp hcmpK
    have hylt : cmp y kx = .lt := (hgood.2.2.1 kx y).mp hky
    have hmemiff :
        q ∈ Set.image (keySet cmp) (restrictSet cmp lo none) ↔
          q ∈ Set.image (keySet cmp) (restrictSet cmp lo (some kx)) := by
      rw [hyq]
      rw [mem_image_restrictSet_iff cmp hgood lo none y,
        mem_image_restrictSet_iff cmp hgood lo (some kx) y]
      simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2]
      constructor
      · intro h
        exact ⟨h.1, hylt⟩
      · intro h
        exact ⟨h.1, trivial⟩
    by_cases hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp lo none)
    · have hmemS := hmemiff.mp hmem
      rw [ite_eq_left hmem, ite_eq_left hmemS]
    · have hmemS :
          q ∉ Set.image (keySet cmp) (restrictSet cmp lo (some kx)) :=
        fun h => hmem (hmemiff.mpr h)
      rw [ite_eq_right hmem, ite_eq_right hmemS]

private theorem restrictDomain_lower_none_eq_some {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (hi : Option κ) (kx : κ)
    (tree : Map κ ν) (horder : keyOrdered cmp kx tree .lt) :
    restrictDomain cmp none hi (toFmap cmp tree) =
      restrictDomain cmp (some kx) hi (toFmap cmp tree) := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup, restrictDomain_lookup]
  by_cases hdef : (toFmap cmp tree).lookup q = none
  · simp [hdef]
  · obtain ⟨y, hyq⟩ := toFmapKeySet cmp q tree hdef
    have hko := (keyOrderedToFmap cmp kx tree .lt hgood).mp horder q hdef
    have hcmpK : keySetCmp cmp kx (keySet cmp y) .lt := by
      rw [← hyq]
      exact hko
    have hky : cmp kx y = .lt := (keySetCmpThm cmp kx y .lt hgood).mp hcmpK
    have hmemiff :
        q ∈ Set.image (keySet cmp) (restrictSet cmp none hi) ↔
          q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) hi) := by
      rw [hyq]
      rw [mem_image_restrictSet_iff cmp hgood none hi y,
        mem_image_restrictSet_iff cmp hgood (some kx) hi y]
      simp only [restrictSet, Set.mem_ofPred_eq, optionCmp]
      constructor
      · intro h
        exact ⟨hky, h.2⟩
      · intro h
        exact ⟨trivial, h.2⟩
    by_cases hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp none hi)
    · have hmemS := hmemiff.mp hmem
      rw [ite_eq_left hmem, ite_eq_left hmemS]
    · have hmemS :
          q ∉ Set.image (keySet cmp) (restrictSet cmp (some kx) hi) :=
        fun h => hmem (hmemiff.mpr h)
      rw [ite_eq_right hmem, ite_eq_right hmemS]

private theorem toFmap_singletonBin {κ ν : Type} (cmp : κ → κ → Ordering)
    (s : Nat) (kx : κ) (x : ν) :
    toFmap cmp (.bin s kx x .tip .tip) =
      (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) ν).updateEq
        (keySet cmp kx, x) := by
  simp [toFmap, HolFiniteMapExact.union_empty_right]

private theorem keyOrdered_of_restrictDomain_upper {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (lo : Option κ) (kx : κ)
    (target : Map κ ν) (m : HolFiniteMapExact (Set κ) ν)
    (hmap : toFmap cmp target = restrictDomain cmp lo (some kx) m) :
    keyOrdered cmp kx target .gt := by
  apply (keyOrderedToFmap cmp kx target .gt hgood).mpr
  intro q hq
  rw [hmap, restrictDomain_lookup] at hq
  by_cases hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp lo (some kx))
  · rw [ite_eq_left hmem] at hq
    rcases (Set.mem_image _ _ _).mp hmem with ⟨y, hy, rfl⟩
    have hykx : cmp y kx = .lt := by
      have h := hy
      simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at h
      exact h.2
    exact (keySetCmpThm cmp kx y .gt hgood).mpr ((hgood.2.2.1 kx y).mpr hykx)
  · rw [ite_eq_right hmem] at hq
    exact absurd rfl hq

private theorem keyOrdered_of_restrictDomain_lower {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (hi : Option κ) (kx : κ)
    (target : Map κ ν) (m : HolFiniteMapExact (Set κ) ν)
    (hmap : toFmap cmp target = restrictDomain cmp (some kx) hi m) :
    keyOrdered cmp kx target .lt := by
  apply (keyOrderedToFmap cmp kx target .lt hgood).mpr
  intro q hq
  rw [hmap, restrictDomain_lookup] at hq
  by_cases hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) hi)
  · rw [ite_eq_left hmem] at hq
    rcases (Set.mem_image _ _ _).mp hmem with ⟨y, hy, rfl⟩
    have hkxy : cmp kx y = .lt := by
      have h := hy
      simp only [restrictSet, Set.mem_ofPred_eq, optionCmp] at h
      exact h.1
    exact (keySetCmpThm cmp kx y .lt hgood).mpr hkxy
  · rw [ite_eq_right hmem] at hq
    exact absurd rfl hq

private theorem union_four_reorder {α β : Type}
    (a b c d : HolFiniteMapExact α β)
    (hbc : ∀ key, c.lookup key ≠ none → b.lookup key ≠ none → False) :
    (a.union c).union (b.union d) = (a.union b).union (c.union d) := by
  rw [union_assoc a c (b.union d), union_assoc a b (c.union d)]
  rw [← union_assoc c b d, HolFiniteMapExact.union_comm c b hbc,
    union_assoc b c d]

/-- HOL `restrict_domain_combine`: the two side restrictions around a key
combine to the full restriction at any other key.
Length note: HOL is 17 lines (2623-2639). Lean is 84 lines for the theorem
(about 4.9x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "restrict_domain_combine"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap,
      Flapjack.Misc.BalancedMap.restrictDomain])]
theorem restrictDomain_combine {κ ν : Type} (cmp : κ → κ → Ordering)
    (kx : κ) (k : Set κ) (blo bhi : Option κ) (tree : Map κ ν)
    (premise : goodCmp cmp ∧ keySet cmp kx ≠ k ∧
      kx ∈ restrictSet cmp blo bhi) :
    ((restrictDomain cmp (some kx) bhi (toFmap cmp tree)).union
      (restrictDomain cmp blo (some kx) (toFmap cmp tree))).lookup k =
    (restrictDomain cmp blo bhi (toFmap cmp tree)).lookup k := by
  rcases premise with ⟨hgood, hne, hkx⟩
  have hR1sub : ∀ q, q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) →
      q ∈ Set.image (keySet cmp) (restrictSet cmp blo bhi) := by
    intro q hq
    rcases (Set.mem_image _ _ _).mp hq with ⟨y, hy, rfl⟩
    exact Set.mem_image_of_mem (keySet cmp)
      (restrictSet_right_subset_of_mem cmp hgood blo bhi hkx hy)
  have hR2sub : ∀ q, q ∈ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) →
      q ∈ Set.image (keySet cmp) (restrictSet cmp blo bhi) := by
    intro q hq
    rcases (Set.mem_image _ _ _).mp hq with ⟨y, hy, rfl⟩
    exact Set.mem_image_of_mem (keySet cmp)
      (restrictSet_left_subset_of_mem cmp hgood blo bhi hkx hy)
  by_cases hk3 : k ∈ Set.image (keySet cmp) (restrictSet cmp blo bhi)
  · have h3 : (restrictDomain cmp blo bhi (toFmap cmp tree)).lookup k =
        (toFmap cmp tree).lookup k := by
      rw [restrictDomain_lookup, ite_eq_left hk3]
    by_cases hk1 : k ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi)
    · have hk2not :
          k ∉ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) := by
        intro h2
        exact image_restrictSet_inter_empty cmp hgood blo bhi kx k h2 hk1
      have h1 : (restrictDomain cmp (some kx) bhi (toFmap cmp tree)).lookup k =
          (toFmap cmp tree).lookup k := by
        rw [restrictDomain_lookup, ite_eq_left hk1]
      have h2 : (restrictDomain cmp blo (some kx) (toFmap cmp tree)).lookup k =
          none := by
        rw [restrictDomain_lookup, ite_eq_right hk2not]
      rw [HolFiniteMapExact.lookup_union, h1, h2, h3]
      cases (toFmap cmp tree).lookup k with
      | none => rfl
      | some v => rfl
    · obtain ⟨y, hy, hyk⟩ := (Set.mem_image _ _ _).mp hk3
      have hne' : keySet cmp y ≠ keySet cmp kx := by
        intro hEq
        apply hne
        rw [← hyk, hEq]
      have hside := mem_restrictSet_side cmp hgood blo bhi hy hne'
      have hkR2 : k ∈ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) := by
        rcases hside with hl | hr
        · rw [← hyk]
          exact Set.mem_image_of_mem (keySet cmp) hl
        · exfalso
          apply hk1
          rw [← hyk]
          exact Set.mem_image_of_mem (keySet cmp) hr
      have h1 : (restrictDomain cmp (some kx) bhi (toFmap cmp tree)).lookup k =
          none := by
        rw [restrictDomain_lookup, ite_eq_right hk1]
      have h2 : (restrictDomain cmp blo (some kx) (toFmap cmp tree)).lookup k =
          (toFmap cmp tree).lookup k := by
        rw [restrictDomain_lookup, ite_eq_left hkR2]
      rw [HolFiniteMapExact.lookup_union, h1, h2, h3]
  · have hk1not :
        k ∉ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) :=
      fun h => hk3 (hR1sub k h)
    have hk2not :
        k ∉ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) :=
      fun h => hk3 (hR2sub k h)
    have h3 : (restrictDomain cmp blo bhi (toFmap cmp tree)).lookup k = none := by
      rw [restrictDomain_lookup, ite_eq_right hk3]
    have h1 : (restrictDomain cmp (some kx) bhi (toFmap cmp tree)).lookup k =
        none := by
      rw [restrictDomain_lookup, ite_eq_right hk1not]
    have h2 : (restrictDomain cmp blo (some kx) (toFmap cmp tree)).lookup k =
        none := by
      rw [restrictDomain_lookup, ite_eq_right hk2not]
    rw [HolFiniteMapExact.lookup_union, h1, h2, h3]

/-- Canonical-map witness for the first `restrict_domain_FMERGE_WITH_KEY`
parameter. -/
theorem holFmapAsFiniteSupportParamWitness_restrictDomain_fmergeWithKey_m1
    {κ ν : Type} (m1 : HolFiniteMapExact (Set κ) ν) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m1) m1.finiteSupport = m1 := by
  cases m1
  rfl

/-- Canonical-map witness for the second `restrict_domain_FMERGE_WITH_KEY`
parameter. -/
theorem holFmapAsFiniteSupportParamWitness_restrictDomain_fmergeWithKey_m2
    {κ ν : Type} (m2 : HolFiniteMapExact (Set κ) ν) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m2) m2.finiteSupport = m2 := by
  cases m2
  rfl

/-- HOL `restrict_domain_FMERGE_WITH_KEY`: restriction distributes through
`FMERGE_WITH_KEY`.
Length note: HOL is 8 lines (2164-2171). Lean is 38 lines including the two
parameter witnesses (about 4.8x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "restrict_domain_FMERGE_WITH_KEY"
  (fmap_as_finite_support_parameters := [m1, m2])]
theorem restrictDomain_fmergeWithKey {κ ν : Type}
    (cmp : κ → κ → Ordering) (lo hi : Option κ)
    (f : Set κ → ν → ν → ν)
    (m1 : HolFiniteMapExact (Set κ) ν) (m2 : HolFiniteMapExact (Set κ) ν) :
    restrictDomain cmp lo hi (fmergeWithKey f m1 m2) =
      fmergeWithKey f (restrictDomain cmp lo hi m1)
        (restrictDomain cmp lo hi m2) := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  by_cases hq : q ∈ Set.image (keySet cmp) (restrictSet cmp lo hi)
  · rw [restrictDomain_lookup, ite_eq_left hq, flookupFmergeWithKey,
      flookupFmergeWithKey]
    simp only [restrictDomain_lookup, hq, ite_true]
  · rw [restrictDomain_lookup, ite_eq_right hq, flookupFmergeWithKey]
    simp [restrictDomain_lookup, hq]

/-- HOL `hedgeUnion_thm`: the recursive merge preserves the invariant and
represents the restricted union of the semantic maps.
Length note: HOL is 119 lines (2708-2826). Lean is 1104 lines for the
helper block and this theorem (about 9.3x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "hedgeUnion_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap,
      Flapjack.Misc.BalancedMap.restrictDomain])]
theorem hedgeUnionThm {κ ν : Type} (cmp : κ → κ → Ordering)
    (blo bhi : Option κ) (t1 t2 : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2 ∧
      boundedAll cmp blo bhi t1 ∧ boundedRoot cmp blo bhi t2) :
    invariant cmp (hedgeUnion cmp blo bhi t1 t2) ∧
      toFmap cmp (hedgeUnion cmp blo bhi t1 t2) =
        restrictDomain cmp blo bhi
          ((toFmap cmp t1).union (toFmap cmp t2)) := by
  classical
  refine (hedgeUnion.induct cmp (fun blo bhi t1 t2 =>
      (goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2 ∧
        boundedAll cmp blo bhi t1 ∧ boundedRoot cmp blo bhi t2) →
      invariant cmp (hedgeUnion cmp blo bhi t1 t2) ∧
        toFmap cmp (hedgeUnion cmp blo bhi t1 t2) =
          restrictDomain cmp blo bhi
            ((toFmap cmp t1).union (toFmap cmp t2)))
    ?_ ?_ ?_ ?_) blo bhi t1 t2 premise
  · intro blo bhi t1 premise
    rw [hedgeUnion.eq_1]
    rcases premise with ⟨hgood, hinv1, _hinv2, hbounded1, _hbounded2⟩
    rw [toFmap, HolFiniteMapExact.union_empty_right]
    exact ⟨hinv1,
      (boundedRestrictId t1 cmp blo bhi ⟨hgood, hbounded1⟩).symm⟩
  · intro blo bhi cachedSize kx x l r premise
    rw [hedgeUnion.eq_2]
    rcases premise with ⟨hgood, _hinv1, hinv2, _hbounded1, hbounded2⟩
    rcases hinv2 with ⟨hs2, hlo2, hro2, hbal2, hil2, hir2⟩
    have hinv2bin : invariant cmp (.bin cachedSize kx x l r) :=
      ⟨hs2, hlo2, hro2, hbal2, hil2, hir2⟩
    have hroot : kx ∈ restrictSet cmp blo bhi :=
      hbounded2 cachedSize kx x l r rfl
    have hfg := filterGtThm cmp blo l ⟨hgood, hil2⟩
    have hfl := filterLtThm cmp bhi r ⟨hgood, hir2⟩
    have hfg_order : keyOrdered cmp kx (filterGt cmp blo l) .gt :=
      keyOrdered_of_toFmap_drestrict cmp kx l (filterGt cmp blo l) .gt hgood
        hlo2 _ (by simpa [restrictDomain] using hfg.2)
    have hfl_order : keyOrdered cmp kx (filterLt cmp bhi r) .lt :=
      keyOrdered_of_toFmap_drestrict cmp kx r (filterLt cmp bhi r) .lt hgood
        hro2 _ (by simpa [restrictDomain] using hfl.2)
    have hlink := linkThm kx x (filterGt cmp blo l) (filterLt cmp bhi r) cmp
      ⟨hgood, hfg.1, hfl.1, hfg_order, hfl_order⟩
    refine ⟨hlink.1, ?_⟩
    rw [hlink.2, hfg.2, hfl.2]
    have hTip : toFmap cmp (.tip : Map κ ν) = HolFiniteMapExact.empty := rfl
    have hT2 : toFmap cmp (.bin cachedSize kx x l r) =
        ((toFmap cmp l).union (toFmap cmp r)).updateEq
          (keySet cmp kx, x) := by simp [toFmap]
    have hExt := restrictDomain_extend cmp cachedSize kx x l r blo bhi
      ⟨hgood, hinv2bin, hroot⟩
    have hLnone := restrictDomain_upper_none_eq_some cmp hgood blo kx l hlo2
    have hRnone := restrictDomain_lower_none_eq_some cmp hgood bhi kx r hro2
    rw [hTip, HolFiniteMapExact.union_empty_left, hT2,
      restrictDomain_update cmp hgood blo bhi _ kx x, ite_eq_left hroot,
      restrictDomain_union cmp blo bhi _ _,
      hLnone, hExt.1, hRnone, hExt.2]
  · intro blo bhi t1 cachedSize kx x hne premise
    have hstep : hedgeUnion cmp blo bhi t1 (.bin cachedSize kx x .tip .tip) =
        insertR cmp kx x t1 :=
      hedgeUnion.eq_3 cmp blo bhi t1 cachedSize kx x hne
    rw [hstep]
    rcases premise with ⟨hgood, hinv1, _hinv2, hbounded1, hbounded2⟩
    have hroot : kx ∈ restrictSet cmp blo bhi :=
      hbounded2 cachedSize kx x .tip .tip rfl
    have hins := insertRThm t1 cmp kx x ⟨hgood, hinv1⟩
    have hKmem : keySet cmp kx ∈
        Set.image (keySet cmp) (restrictSet cmp blo bhi) :=
      Set.mem_image_of_mem (keySet cmp) hroot
    have hM2R : restrictDomain cmp blo bhi
        (toFmap cmp (.bin cachedSize kx x .tip .tip)) =
        toFmap cmp (.bin cachedSize kx x .tip .tip) := by
      rw [toFmap_singletonBin]
      apply HolFiniteMapExact.ext_lookup
      intro q
      rw [restrictDomain_lookup]
      by_cases hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp blo bhi)
      · rw [ite_eq_left hmem]
      · rw [ite_eq_right hmem]
        simp only [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
        by_cases hq : q = keySet cmp kx
        · exact absurd (hq ▸ hKmem) hmem
        · simp [hq]
    have hR : restrictDomain cmp blo bhi
        ((toFmap cmp t1).union
          (toFmap cmp (.bin cachedSize kx x .tip .tip))) =
        (toFmap cmp t1).union
          (toFmap cmp (.bin cachedSize kx x .tip .tip)) := by
      rw [restrictDomain_union cmp blo bhi _ _,
        boundedRestrictId t1 cmp blo bhi ⟨hgood, hbounded1⟩, hM2R]
    rw [hins.2, hR]
    refine ⟨hins.1, ?_⟩
    by_cases hpresent : (toFmap cmp t1).lookup (keySet cmp kx) ≠ none
    · rw [ite_eq_left hpresent]
      have hsingle : toFmap cmp (.bin cachedSize kx x .tip .tip) =
          (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) ν).updateEq
            (keySet cmp kx, x) := toFmap_singletonBin cmp cachedSize kx x
      have hunion : (toFmap cmp t1).union
          (toFmap cmp (.bin cachedSize kx x .tip .tip)) = toFmap cmp t1 := by
        apply HolFiniteMapExact.ext_lookup
        intro q
        rw [HolFiniteMapExact.lookup_union, hsingle,
          HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
        cases hlook : (toFmap cmp t1).lookup q with
        | some v => rfl
        | none =>
            have hqK : q ≠ keySet cmp kx := by
              intro hq
              apply hpresent
              rw [← hq]
              exact hlook
            simp [hqK]
      rw [hunion]
    · rw [ite_eq_right hpresent]
      have hsingle : toFmap cmp (.bin cachedSize kx x .tip .tip) =
          (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) ν).updateEq
            (keySet cmp kx, x) := toFmap_singletonBin cmp cachedSize kx x
      have hunion : (toFmap cmp t1).union
          (toFmap cmp (.bin cachedSize kx x .tip .tip)) =
          (toFmap cmp t1).updateEq (keySet cmp kx, x) := by
        apply HolFiniteMapExact.ext_lookup
        intro q
        rw [HolFiniteMapExact.lookup_union, hsingle,
          HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
          HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
        by_cases hq : q = keySet cmp kx
        · rw [hq]
          have hnone : (toFmap cmp t1).lookup (keySet cmp kx) = none := by
            cases hlook : (toFmap cmp t1).lookup (keySet cmp kx) with
            | none => rfl
            | some v =>
                have hne : (toFmap cmp t1).lookup (keySet cmp kx) ≠ none := by
                  rw [hlook]
                  simp
                exact absurd hne hpresent
          rw [hnone]
          simp
        · rw [ite_eq_right hq, ite_eq_right hq]
          cases (toFmap cmp t1).lookup q with
          | none => simp
          | some v => simp
      rw [hunion]
  · intro blo bhi cachedSize kx x l r t2 hne hne2 ihl ihr premise
    have hstep : hedgeUnion cmp blo bhi (.bin cachedSize kx x l r) t2 =
        link kx x
          (hedgeUnion cmp blo (some kx) l (trim cmp blo (some kx) t2))
          (hedgeUnion cmp (some kx) bhi r (trim cmp (some kx) bhi t2)) :=
      hedgeUnion.eq_4 cmp blo bhi t2 cachedSize kx x l r hne hne2
    rw [hstep]
    rcases premise with ⟨hgood, hinv1, hinv2, hbounded1, hbounded2⟩
    have hinv1bin : invariant cmp (.bin cachedSize kx x l r) := hinv1
    rcases hinv1 with ⟨_hs1, hlo1, hro1, _hbal1, hil1, hir1⟩
    simp only [boundedAll] at hbounded1
    obtain ⟨hroot1, hbl1, hbr1⟩ := hbounded1
    cases t2 with
    | tip => exact absurd rfl hne
    | bin cachedSize2 ky y ly ry =>
      have hroot2 : ky ∈ restrictSet cmp blo bhi :=
        hbounded2 cachedSize2 ky y ly ry rfl
      rcases hinv2 with ⟨hs2, hlo2, hro2, hbal2, hil2, hir2⟩
      have hinv2bin : invariant cmp (.bin cachedSize2 ky y ly ry) :=
        ⟨hs2, hlo2, hro2, hbal2, hil2, hir2⟩
      have htrimL := trimThm (.bin cachedSize2 ky y ly ry) blo (some kx) cmp
        ⟨hgood, hinv2bin⟩
      have htrimR := trimThm (.bin cachedSize2 ky y ly ry) (some kx) bhi cmp
        ⟨hgood, hinv2bin⟩
      obtain ⟨hinvTrimL, hboundTrimL, _hsubTrimL, hrestrTrimL⟩ := htrimL
      obtain ⟨hinvTrimR, hboundTrimR, _hsubTrimR, hrestrTrimR⟩ := htrimR
      have hshrinkL := boundedAll_shrink1 l blo bhi cmp kx
        ⟨hgood, hbl1, hlo1⟩
      have hshrinkR := boundedAll_shrink2 r blo bhi cmp kx
        ⟨hgood, hbr1, hro1⟩
      have hL := ihl ⟨hgood, hil1, hinvTrimL, hshrinkL, hboundTrimL⟩
      have hR := ihr ⟨hgood, hir1, hinvTrimR, hshrinkR, hboundTrimR⟩
      obtain ⟨hinvL, hmapL⟩ := hL
      obtain ⟨hinvR, hmapR⟩ := hR
      have hExt := restrictDomain_extend cmp cachedSize kx x l r blo bhi
        ⟨hgood, hinv1bin, hroot1⟩
      have hmapL' : toFmap cmp
          (hedgeUnion cmp blo (some kx) l
            (trim cmp blo (some kx) (.bin cachedSize2 ky y ly ry))) =
          (restrictDomain cmp blo bhi (toFmap cmp l)).union
            (restrictDomain cmp blo (some kx)
              (toFmap cmp (.bin cachedSize2 ky y ly ry))) := by
        rw [hmapL, restrictDomain_union cmp blo (some kx) _ _,
          hExt.1, hrestrTrimL]
      have hmapR' : toFmap cmp
          (hedgeUnion cmp (some kx) bhi r
            (trim cmp (some kx) bhi (.bin cachedSize2 ky y ly ry))) =
          (restrictDomain cmp blo bhi (toFmap cmp r)).union
            (restrictDomain cmp (some kx) bhi
              (toFmap cmp (.bin cachedSize2 ky y ly ry))) := by
        rw [hmapR, restrictDomain_union cmp (some kx) bhi _ _,
          hExt.2, hrestrTrimR]
      have horderL := keyOrdered_of_restrictDomain_upper cmp hgood blo kx
        (hedgeUnion cmp blo (some kx) l
          (trim cmp blo (some kx) (.bin cachedSize2 ky y ly ry)))
        ((toFmap cmp l).union (toFmap cmp (trim cmp blo (some kx)
          (.bin cachedSize2 ky y ly ry)))) hmapL
      have horderR := keyOrdered_of_restrictDomain_lower cmp hgood bhi kx
        (hedgeUnion cmp (some kx) bhi r
          (trim cmp (some kx) bhi (.bin cachedSize2 ky y ly ry)))
        ((toFmap cmp r).union (toFmap cmp (trim cmp (some kx) bhi
          (.bin cachedSize2 ky y ly ry)))) hmapR
      have hlink := linkThm kx x
        (hedgeUnion cmp blo (some kx) l
          (trim cmp blo (some kx) (.bin cachedSize2 ky y ly ry)))
        (hedgeUnion cmp (some kx) bhi r
          (trim cmp (some kx) bhi (.bin cachedSize2 ky y ly ry)))
        cmp ⟨hgood, hinvL, hinvR, horderL, horderR⟩
      have hCDdisj : ∀ key,
          (restrictDomain cmp blo (some kx)
            (toFmap cmp (.bin cachedSize2 ky y ly ry))).lookup key ≠ none →
          (restrictDomain cmp (some kx) bhi
            (toFmap cmp (.bin cachedSize2 ky y ly ry))).lookup key ≠ none →
          False := by
        intro q hC hD
        have hCmem :
            q ∈ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) := by
          by_contra hnot
          rw [restrictDomain_lookup, ite_eq_right hnot] at hC
          exact hC rfl
        have hDmem :
            q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) := by
          by_contra hnot
          rw [restrictDomain_lookup, ite_eq_right hnot] at hD
          exact hD rfl
        exact image_restrictSet_inter_empty cmp hgood blo bhi kx q hCmem hDmem
      have hCBdisj : ∀ key,
          (restrictDomain cmp blo (some kx)
            (toFmap cmp (.bin cachedSize2 ky y ly ry))).lookup key ≠ none →
          (restrictDomain cmp blo bhi (toFmap cmp r)).lookup key ≠ none →
          False := by
        intro q hC hB
        have hCmem :
            q ∈ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) := by
          by_contra hnot
          rw [restrictDomain_lookup, ite_eq_right hnot] at hC
          exact hC rfl
        have hB' : (restrictDomain cmp (some kx) bhi
            (toFmap cmp r)).lookup q ≠ none := by
          rw [hExt.2]
          exact hB
        have hBmem :
            q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) := by
          by_contra hnot
          rw [restrictDomain_lookup, ite_eq_right hnot] at hB'
          exact hB' rfl
        exact image_restrictSet_inter_empty cmp hgood blo bhi kx q hCmem hBmem
      have hCDcombine : ∀ q, q ≠ keySet cmp kx →
          ((restrictDomain cmp blo (some kx)
            (toFmap cmp (.bin cachedSize2 ky y ly ry))).union
           (restrictDomain cmp (some kx) bhi
            (toFmap cmp (.bin cachedSize2 ky y ly ry)))).lookup q =
          (restrictDomain cmp blo bhi
            (toFmap cmp (.bin cachedSize2 ky y ly ry))).lookup q := by
        intro q hneq
        have hc := restrictDomain_combine cmp kx q blo bhi
          (.bin cachedSize2 ky y ly ry)
          ⟨hgood, fun h => hneq h.symm, hroot1⟩
        have hcomm := HolFiniteMapExact.union_comm
          (restrictDomain cmp blo (some kx)
            (toFmap cmp (.bin cachedSize2 ky y ly ry)))
          (restrictDomain cmp (some kx) bhi
            (toFmap cmp (.bin cachedSize2 ky y ly ry))) hCDdisj
        rw [← hcomm] at hc
        exact hc
      have hRHS : restrictDomain cmp blo bhi
          ((toFmap cmp (.bin cachedSize kx x l r)).union
            (toFmap cmp (.bin cachedSize2 ky y ly ry))) =
          (((restrictDomain cmp blo bhi (toFmap cmp l)).union
            (restrictDomain cmp blo bhi (toFmap cmp r))).union
            (restrictDomain cmp blo bhi
              (toFmap cmp (.bin cachedSize2 ky y ly ry)))).updateEq
            (keySet cmp kx, x) := by
        have hT1 : toFmap cmp (.bin cachedSize kx x l r) =
            ((toFmap cmp l).union (toFmap cmp r)).updateEq
              (keySet cmp kx, x) := by simp [toFmap]
        rw [hT1, HolFiniteMapExact.union_updateEq_left]
        rw [restrictDomain_update cmp hgood blo bhi _ kx x,
          ite_eq_left hroot1]
        rw [restrictDomain_union cmp blo bhi _ _,
          restrictDomain_union cmp blo bhi (toFmap cmp l) (toFmap cmp r)]
      refine ⟨hlink.1, ?_⟩
      rw [hlink.2, hRHS, hmapL', hmapR']
      rw [union_four_reorder
        (restrictDomain cmp blo bhi (toFmap cmp l))
        (restrictDomain cmp blo bhi (toFmap cmp r))
        (restrictDomain cmp blo (some kx)
          (toFmap cmp (.bin cachedSize2 ky y ly ry)))
        (restrictDomain cmp (some kx) bhi
          (toFmap cmp (.bin cachedSize2 ky y ly ry))) hCBdisj]
      apply HolFiniteMapExact.ext_lookup
      intro q
      rw [HolFiniteMapExact.lookup_updateEq,
        HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, FUPDATE_HOL]
      by_cases hq : q = keySet cmp kx
      · subst hq
        simp
      · rw [ite_eq_right hq, ite_eq_right hq]
        conv_lhs => rw [HolFiniteMapExact.lookup_union]
        conv_rhs => rw [HolFiniteMapExact.lookup_union]
        cases hF : ((restrictDomain cmp blo bhi (toFmap cmp l)).union
            (restrictDomain cmp blo bhi (toFmap cmp r))).lookup q with
        | some v => rfl
        | none =>
            rw [hCDcombine q hq]

/-- HOL `union_thm`: left-biased union preserves invariants and represents
the semantic union.  HOL's unused `blo : β` and `bhi : γ` binders are omitted
as vacuous. The used binder order is cmp, t1, t2.
Length note: HOL is 24 lines (2834-2857). Lean is 43 lines (about 1.8x,
under 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "union_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])]
theorem unionThm {κ ν : Type} (cmp : κ → κ → Ordering)
    (t1 t2 : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2) :
    invariant cmp (union cmp t1 t2) ∧
      toFmap cmp (union cmp t1 t2) =
        (toFmap cmp t1).union (toFmap cmp t2) := by
  classical
  rcases premise with ⟨hgood, hinv1, hinv2⟩
  cases t1 with
  | tip =>
      have hunion : union cmp (.tip : Map κ ν) t2 = t2 := rfl
      rw [hunion]
      refine ⟨hinv2, ?_⟩
      rw [toFmap, HolFiniteMapExact.union_empty_left]
  | bin s1 k1 v1 l1 r1 =>
      cases t2 with
      | tip =>
          have hunion : union cmp (.bin s1 k1 v1 l1 r1) (.tip : Map κ ν) =
              .bin s1 k1 v1 l1 r1 := rfl
          rw [hunion]
          refine ⟨hinv1, ?_⟩
          have hTip : toFmap cmp (.tip : Map κ ν) = HolFiniteMapExact.empty :=
            rfl
          rw [hTip, HolFiniteMapExact.union_empty_right]
      | bin s2 k2 v2 l2 r2 =>
          have hunion : union cmp (.bin s1 k1 v1 l1 r1)
              (.bin s2 k2 v2 l2 r2) =
              hedgeUnion cmp none none (.bin s1 k1 v1 l1 r1)
                (.bin s2 k2 v2 l2 r2) := rfl
          rw [hunion]
          have hhu := hedgeUnionThm cmp none none
            (.bin s1 k1 v1 l1 r1) (.bin s2 k2 v2 l2 r2)
            ⟨hgood, hinv1, hinv2, boundedAll_none cmp _, boundedRoot_none_none cmp _⟩
          have hRes : restrictDomain cmp none none
              ((toFmap cmp (.bin s1 k1 v1 l1 r1)).union
                (toFmap cmp (.bin s2 k2 v2 l2 r2))) =
              (toFmap cmp (.bin s1 k1 v1 l1 r1)).union
                (toFmap cmp (.bin s2 k2 v2 l2 r2)) := by
            rw [restrictDomain_union cmp none none _ _,
              boundedRestrictId _ cmp none none ⟨hgood, boundedAll_none cmp _⟩,
              boundedRestrictId _ cmp none none ⟨hgood, boundedAll_none cmp _⟩]
          refine ⟨hhu.1, ?_⟩
          rw [hhu.2, hRes]

/-- HOL `lookup_union`: lookup of the left-biased union follows the left
branch when defined and otherwise the right branch.
Length note: HOL is 8 lines (2859-2866). Lean is 14 lines (about 1.75x,
under 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "lookup_union"]
theorem lookupUnion {κ ν : Type} (cmp : κ → κ → Ordering)
    (t1 t2 : Map κ ν) (k : κ)
    (premise : goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2) :
    lookup cmp k (union cmp t1 t2) =
      match lookup cmp k t1 with
      | none => lookup cmp k t2
      | some v => some v := by
  rcases premise with ⟨hgood, hinv1, hinv2⟩
  have hu := unionThm cmp t1 t2 ⟨hgood, hinv1, hinv2⟩
  rw [lookupThm cmp k (union cmp t1 t2) ⟨hgood, hu.1⟩, hu.2,
    HolFiniteMapExact.lookup_union]
  rw [lookupThm cmp k t1 ⟨hgood, hinv1⟩,
    lookupThm cmp k t2 ⟨hgood, hinv2⟩]
  rfl

end Flapjack.Misc.BalancedMap
