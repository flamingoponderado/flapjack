module

public import Flapjack.Misc.BalancedMap.Restrict
public import Flapjack.Misc.BalancedMap.Union
public import Flapjack.Misc.BalancedMap.KeySets
public import Flapjack.Misc.BalancedMap.InvariantSemantics
public import Flapjack.Misc.BalancedMap.KeyOrderedSemantics
public import Flapjack.Misc.BalancedMap.DeleteCorrect.Infrastructure
public import Flapjack.FiniteMap.SubmapExact

@[expose] public section

/-!
# Balanced-map `trim` correctness

Ports `Theorem trim_thm` from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:2178-2214`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

private theorem cmpEqLt {κ : Type} {cmp : κ → κ → Ordering} (hgood : goodCmp cmp)
    {x y z : κ} (h1 : cmp x y = .eq) (h2 : cmp y z = .lt) : cmp x z = .lt :=
  hgood.2.2.2.1 x y z ⟨h1, h2⟩

private theorem cmpLtEq {κ : Type} {cmp : κ → κ → Ordering} (hgood : goodCmp cmp)
    {x y z : κ} (h1 : cmp x y = .lt) (h2 : cmp y z = .eq) : cmp x z = .lt :=
  hgood.2.2.2.2.1 x y z ⟨h1, h2⟩

private theorem cmpLtLt {κ : Type} {cmp : κ → κ → Ordering} (hgood : goodCmp cmp)
    {x y z : κ} (h1 : cmp x y = .lt) (h2 : cmp y z = .lt) : cmp x z = .lt :=
  hgood.2.2.2.2.2.2 x y z ⟨h1, h2⟩

private theorem mem_restrictSet_of_keySet_eq {κ : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) (lo hi : Option κ) {k k' : κ}
    (hk' : k' ∈ restrictSet cmp lo hi)
    (hset : keySet cmp k' = keySet cmp k) :
    k ∈ restrictSet cmp lo hi := by
  have hcmp : cmp k' k = .eq := (keySetEq cmp k' k hgood).mp hset
  have hcmp' : cmp k k' = .eq := hgood.2.1 k' k hcmp
  simp only [restrictSet, Set.mem_ofPred_eq] at hk' ⊢
  refine ⟨?_, ?_⟩
  · cases lo with
    | none => rfl
    | some lower =>
        have hlt' : cmp lower k' = .lt := by
          simpa [optionCmp] using hk'.1
        simpa [optionCmp] using cmpLtEq hgood hlt' hcmp
  · cases hi with
    | none => rfl
    | some upper =>
        have hlt' : cmp k' upper = .lt := by
          simpa [optionCmp2] using hk'.2
        simpa [optionCmp2] using cmpEqLt hgood hcmp' hlt'

private theorem mem_restrictSet_of_mem_image_keySet {κ : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (lo hi : Option κ)
    {x : κ} {q : Set κ}
    (hq : q ∈ Set.image (keySet cmp) (restrictSet cmp lo hi))
    (hxq : q = keySet cmp x) :
    x ∈ restrictSet cmp lo hi := by
  rcases (Set.mem_image (keySet cmp) (restrictSet cmp lo hi) q).mp hq with
    ⟨k, hk, rfl⟩
  exact mem_restrictSet_of_keySet_eq cmp hgood lo hi hk hxq

private theorem not_mem_restrictSet_some_lower {κ : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) {lower root : κ}
    (h : cmp root lower = .lt ∨ cmp root lower = .eq) (hi : Option κ) :
    root ∉ restrictSet cmp (some lower) hi := by
  intro hmem
  simp only [restrictSet, Set.mem_ofPred_eq, optionCmp] at hmem
  have hlt : cmp lower root = .lt := hmem.1
  rcases h with h | h
  · have hgt : cmp lower root = .gt := (hgood.2.2.1 lower root).mpr h
    cases hlt.symm.trans hgt
  · have heq : cmp lower root = .eq := hgood.2.1 root lower h
    cases hlt.symm.trans heq

private theorem not_mem_restrictSet_some_upper {κ : Type} (cmp : κ → κ → Ordering)
    {upper root : κ} (h : cmp root upper = .gt ∨ cmp root upper = .eq)
    (lo : Option κ) :
    root ∉ restrictSet cmp lo (some upper) := by
  intro hmem
  simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at hmem
  have hlt : cmp root upper = .lt := hmem.2
  rcases h with h | h
  · cases hlt.symm.trans h
  · cases hlt.symm.trans h

private theorem left_not_mem_image_some_lower {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp)
    (root lower : κ) (left : Map κ ν)
    (hlo : keyOrdered cmp root left .gt)
    (hrootLe : cmp root lower = .lt ∨ cmp root lower = .eq)
    (hi : Option κ) :
    ∀ q, (toFmap cmp left).lookup q ≠ none →
      q ∉ Set.image (keySet cmp) (restrictSet cmp (some lower) hi) := by
  intro q hq hqmem
  obtain ⟨x, hxq⟩ := toFmapKeySet cmp q left hq
  have hxres : x ∈ restrictSet cmp (some lower) hi :=
    mem_restrictSet_of_mem_image_keySet cmp hgood (some lower) hi hqmem hxq
  have hxdef : (toFmap cmp left).lookup (keySet cmp x) ≠ none := by
    simpa [hxq] using hq
  have hrootx : cmp root x = .gt := by
    have hko := (keyOrderedToFmap cmp root left .gt hgood).mp hlo
      (keySet cmp x) hxdef
    exact (keySetCmpThm cmp root x .gt hgood).mp hko
  have hxroot : cmp x root = .lt := (hgood.2.2.1 root x).mp hrootx
  have hxLower : cmp x lower = .lt := by
    rcases hrootLe with h | h
    · exact cmpLtLt hgood hxroot h
    · exact cmpLtEq hgood hxroot h
  have hmem := hxres
  simp only [restrictSet, Set.mem_ofPred_eq, optionCmp] at hmem
  have hlowerx : cmp lower x = .lt := hmem.1
  have hgt : cmp lower x = .gt := (hgood.2.2.1 lower x).mpr hxLower
  cases hlowerx.symm.trans hgt

private theorem right_not_mem_image_some_upper {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp)
    (root upper : κ) (right : Map κ ν)
    (hro : keyOrdered cmp root right .lt)
    (hrootGe : cmp root upper = .gt ∨ cmp root upper = .eq)
    (lo : Option κ) :
    ∀ q, (toFmap cmp right).lookup q ≠ none →
      q ∉ Set.image (keySet cmp) (restrictSet cmp lo (some upper)) := by
  intro q hq hqmem
  obtain ⟨x, hxq⟩ := toFmapKeySet cmp q right hq
  have hxres : x ∈ restrictSet cmp lo (some upper) :=
    mem_restrictSet_of_mem_image_keySet cmp hgood lo (some upper) hqmem hxq
  have hxdef : (toFmap cmp right).lookup (keySet cmp x) ≠ none := by
    simpa [hxq] using hq
  have hrootx : cmp root x = .lt := by
    have hko := (keyOrderedToFmap cmp root right .lt hgood).mp hro
      (keySet cmp x) hxdef
    exact (keySetCmpThm cmp root x .lt hgood).mp hko
  have hupperx : cmp upper x = .lt := by
    rcases hrootGe with h | h
    · have hupperRoot : cmp upper root = .lt := (hgood.2.2.1 root upper).mp h
      exact cmpLtLt hgood hupperRoot hrootx
    · have hupperRoot : cmp upper root = .eq := hgood.2.1 root upper h
      exact cmpEqLt hgood hupperRoot hrootx
  have hmem := hxres
  simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at hmem
  have hxupper : cmp x upper = .lt := hmem.2
  have hgt : cmp upper x = .gt := (hgood.2.2.1 upper x).mpr hxupper
  cases hupperx.symm.trans hgt

private theorem toFmap_left_submap_bin {κ ν : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) (s : Nat) (root : κ) (value : ν)
    (left right : Map κ ν)
    (hinv : invariant cmp (.bin s root value left right)) :
    (toFmap cmp left).submap (toFmap cmp (.bin s root value left right)) := by
  intro query found hq
  have hlo := hinv.2.1
  have hrootNe : query ≠ keySet cmp root := by
    intro heq
    subst heq
    have hnone := lookup_keySet_none_of_keyOrdered cmp hgood root left .gt hlo
      (by simp)
    rw [hnone] at hq
    simp at hq
  rw [toFmap_bin_lookup cmp s root value left right query,
    ite_eq_right hrootNe]
  simp [hq]

private theorem toFmap_right_submap_bin {κ ν : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) (s : Nat) (root : κ) (value : ν)
    (left right : Map κ ν)
    (hinv : invariant cmp (.bin s root value left right)) :
    (toFmap cmp right).submap (toFmap cmp (.bin s root value left right)) := by
  intro query found hq
  have hro := hinv.2.2.1
  have hrootNe : query ≠ keySet cmp root := by
    intro heq
    subst heq
    have hnone := lookup_keySet_none_of_keyOrdered cmp hgood root right .lt hro
      (by simp)
    rw [hnone] at hq
    simp at hq
  have hdisj := (invProps cmp s root value left right ⟨hgood, hinv⟩).1
  have hleftNone : (toFmap cmp left).lookup query = none := by
    by_contra hne
    have hmemLeft :
        query ∈ {keys | (toFmap cmp left).lookup keys ≠ none} := by
      simp [hne]
    have hmemRight :
        query ∈ {keys | (toFmap cmp right).lookup keys ≠ none} := by
      simp [hq]
    exact (Set.disjoint_left.mp hdisj hmemLeft) hmemRight
  rw [toFmap_bin_lookup cmp s root value left right query,
    ite_eq_right hrootNe, hleftNone]
  simp [hq]

private theorem restrictDomain_bin_eq_right {κ ν : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) (s : Nat) (root : κ) (value : ν) (left right : Map κ ν)
    (lo hi : Option κ)
    (hrootOut : root ∉ restrictSet cmp lo hi)
    (hleftOut : ∀ q, (toFmap cmp left).lookup q ≠ none →
      q ∉ Set.image (keySet cmp) (restrictSet cmp lo hi)) :
    restrictDomain cmp lo hi (toFmap cmp (.bin s root value left right)) =
      restrictDomain cmp lo hi (toFmap cmp right) := by
  apply HolFiniteMapExact.ext_lookup
  intro query
  simp only [restrictDomain, HolFiniteMapExact.flookupDrestrict]
  by_cases hq : query ∈ Set.image (keySet cmp) (restrictSet cmp lo hi)
  · rw [ite_eq_left hq, ite_eq_left hq]
    have hrootNe : query ≠ keySet cmp root := by
      intro heq
      apply hrootOut
      exact mem_restrictSet_of_mem_image_keySet cmp hgood lo hi hq heq
    have hleftNone : (toFmap cmp left).lookup query = none := by
      by_contra hne
      exact hleftOut query hne hq
    rw [toFmap_bin_lookup cmp s root value left right query,
      ite_eq_right hrootNe, hleftNone]
  · rw [ite_eq_right hq, ite_eq_right hq]

private theorem restrictDomain_bin_eq_left {κ ν : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) (s : Nat) (root : κ) (value : ν) (left right : Map κ ν)
    (lo hi : Option κ)
    (hrootOut : root ∉ restrictSet cmp lo hi)
    (hrightOut : ∀ q, (toFmap cmp right).lookup q ≠ none →
      q ∉ Set.image (keySet cmp) (restrictSet cmp lo hi)) :
    restrictDomain cmp lo hi (toFmap cmp (.bin s root value left right)) =
      restrictDomain cmp lo hi (toFmap cmp left) := by
  apply HolFiniteMapExact.ext_lookup
  intro query
  simp only [restrictDomain, HolFiniteMapExact.flookupDrestrict]
  by_cases hq : query ∈ Set.image (keySet cmp) (restrictSet cmp lo hi)
  · rw [ite_eq_left hq, ite_eq_left hq]
    have hrootNe : query ≠ keySet cmp root := by
      intro heq
      apply hrootOut
      exact mem_restrictSet_of_mem_image_keySet cmp hgood lo hi hq heq
    have hrightNone : (toFmap cmp right).lookup query = none := by
      by_contra hne
      exact hrightOut query hne hq
    rw [toFmap_bin_lookup cmp s root value left right query,
      ite_eq_right hrootNe]
    cases hl : (toFmap cmp left).lookup query with
    | some found => rfl
    | none =>
        simp [hrightNone]
  · rw [ite_eq_right hq, ite_eq_right hq]

private theorem trimHelpGreater_correct {κ ν : Type} (cmp : κ → κ → Ordering)
    (lo : κ) (tree : Map κ ν) (hgood : goodCmp cmp) :
    invariant cmp tree →
    invariant cmp (trimHelpGreater cmp lo tree) ∧
    boundedRoot cmp (some lo) none (trimHelpGreater cmp lo tree) ∧
    (toFmap cmp (trimHelpGreater cmp lo tree)).submap (toFmap cmp tree) ∧
    restrictDomain cmp (some lo) none (toFmap cmp (trimHelpGreater cmp lo tree)) =
      restrictDomain cmp (some lo) none (toFmap cmp tree) := by
  revert hgood
  induction tree with
  | tip =>
      intro hgood hinv
      simp [trimHelpGreater, boundedRoot, invariant, HolFiniteMapExact.submap,
        toFmap]
  | bin s root value left right ihleft ihright =>
      intro hgood hinv
      have hlo : keyOrdered cmp root left .gt := hinv.2.1
      have hro : keyOrdered cmp root right .lt := hinv.2.2.1
      have hil : invariant cmp left := hinv.2.2.2.2.1
      have hir : invariant cmp right := hinv.2.2.2.2.2
      by_cases hcond : cmp root lo = .lt ∨ cmp root lo = .eq
      · have hrec := ihright hgood hir
        have hstep : trimHelpGreater cmp lo (.bin s root value left right) =
            trimHelpGreater cmp lo right := by
          simp [trimHelpGreater, hcond]
        rw [hstep]
        refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
        · exact HolFiniteMapExact.submap_trans hrec.2.2.1
            (toFmap_right_submap_bin cmp hgood s root value left right hinv)
        · rw [hrec.2.2.2]
          exact (restrictDomain_bin_eq_right cmp hgood s root value left right
            (some lo) none
            (not_mem_restrictSet_some_lower cmp hgood hcond none)
            (left_not_mem_image_some_lower cmp hgood root lo left hlo hcond none)).symm
      · have hgt : cmp root lo = .gt := by
          cases hc : cmp root lo with
          | lt => exact absurd (Or.inl hc) hcond
          | eq => exact absurd (Or.inr hc) hcond
          | gt => rfl
        have hstep : trimHelpGreater cmp lo (.bin s root value left right) =
            .bin s root value left right := by
          simp [trimHelpGreater, hcond]
        rw [hstep]
        have hrootRestrict : root ∈ restrictSet cmp (some lo) none := by
          simp [restrictSet, optionCmp, optionCmp2,
            (hgood.2.2.1 root lo).mp hgt]
        have hbounded : boundedRoot cmp (some lo) none
            (.bin s root value left right) := by
          intro s' k' v' l' r' hbin
          cases hbin
          exact hrootRestrict
        refine ⟨hinv, hbounded,
          HolFiniteMapExact.submap_refl _, ?_⟩
        rfl

private theorem trimHelpLesser_correct {κ ν : Type} (cmp : κ → κ → Ordering)
    (hi : κ) (tree : Map κ ν) (hgood : goodCmp cmp) :
    invariant cmp tree →
    invariant cmp (trimHelpLesser cmp hi tree) ∧
    boundedRoot cmp none (some hi) (trimHelpLesser cmp hi tree) ∧
    (toFmap cmp (trimHelpLesser cmp hi tree)).submap (toFmap cmp tree) ∧
    restrictDomain cmp none (some hi) (toFmap cmp (trimHelpLesser cmp hi tree)) =
      restrictDomain cmp none (some hi) (toFmap cmp tree) := by
  revert hgood
  induction tree with
  | tip =>
      intro hgood hinv
      simp [trimHelpLesser, boundedRoot, invariant, HolFiniteMapExact.submap,
        toFmap]
  | bin s root value left right ihleft ihright =>
      intro hgood hinv
      have hlo : keyOrdered cmp root left .gt := hinv.2.1
      have hro : keyOrdered cmp root right .lt := hinv.2.2.1
      have hil : invariant cmp left := hinv.2.2.2.2.1
      have hir : invariant cmp right := hinv.2.2.2.2.2
      by_cases hcond : cmp root hi = .gt ∨ cmp root hi = .eq
      · have hrec := ihleft hgood hil
        have hstep : trimHelpLesser cmp hi (.bin s root value left right) =
            trimHelpLesser cmp hi left := by
          simp [trimHelpLesser, hcond]
        rw [hstep]
        refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
        · exact HolFiniteMapExact.submap_trans hrec.2.2.1
            (toFmap_left_submap_bin cmp hgood s root value left right hinv)
        · rw [hrec.2.2.2]
          exact (restrictDomain_bin_eq_left cmp hgood s root value left right
            none (some hi)
            (not_mem_restrictSet_some_upper cmp hcond none)
            (right_not_mem_image_some_upper cmp hgood root hi right hro hcond none)).symm
      · have hlt : cmp root hi = .lt := by
          cases hc : cmp root hi with
          | lt => rfl
          | eq => exact absurd (Or.inr hc) hcond
          | gt => exact absurd (Or.inl hc) hcond
        have hstep : trimHelpLesser cmp hi (.bin s root value left right) =
            .bin s root value left right := by
          simp [trimHelpLesser, hcond]
        rw [hstep]
        have hrootRestrict : root ∈ restrictSet cmp none (some hi) := by
          simp [restrictSet, optionCmp, optionCmp2, hlt]
        have hbounded : boundedRoot cmp none (some hi)
            (.bin s root value left right) := by
          intro s' k' v' l' r' hbin
          cases hbin
          exact hrootRestrict
        refine ⟨hinv, hbounded,
          HolFiniteMapExact.submap_refl _, ?_⟩
        rfl

private theorem trimHelpMiddle_correct {κ ν : Type} (cmp : κ → κ → Ordering)
    (lo hi : κ) (tree : Map κ ν) (hgood : goodCmp cmp) :
    invariant cmp tree →
    invariant cmp (trimHelpMiddle cmp lo hi tree) ∧
    boundedRoot cmp (some lo) (some hi) (trimHelpMiddle cmp lo hi tree) ∧
    (toFmap cmp (trimHelpMiddle cmp lo hi tree)).submap (toFmap cmp tree) ∧
    restrictDomain cmp (some lo) (some hi)
        (toFmap cmp (trimHelpMiddle cmp lo hi tree)) =
      restrictDomain cmp (some lo) (some hi) (toFmap cmp tree) := by
  revert hgood
  induction tree with
  | tip =>
      intro hgood hinv
      simp [trimHelpMiddle, boundedRoot, invariant, HolFiniteMapExact.submap,
        toFmap]
  | bin s root value left right ihleft ihright =>
      intro hgood hinv
      have hlo : keyOrdered cmp root left .gt := hinv.2.1
      have hro : keyOrdered cmp root right .lt := hinv.2.2.1
      have hil : invariant cmp left := hinv.2.2.2.2.1
      have hir : invariant cmp right := hinv.2.2.2.2.2
      by_cases hcond1 : cmp root lo = .lt ∨ cmp root lo = .eq
      · have hrec := ihright hgood hir
        have hstep : trimHelpMiddle cmp lo hi (.bin s root value left right) =
            trimHelpMiddle cmp lo hi right := by
          simp [trimHelpMiddle, hcond1]
        rw [hstep]
        refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
        · exact HolFiniteMapExact.submap_trans hrec.2.2.1
            (toFmap_right_submap_bin cmp hgood s root value left right hinv)
        · rw [hrec.2.2.2]
          exact (restrictDomain_bin_eq_right cmp hgood s root value left right
            (some lo) (some hi)
            (not_mem_restrictSet_some_lower cmp hgood hcond1 (some hi))
            (left_not_mem_image_some_lower cmp hgood root lo left hlo hcond1
              (some hi))).symm
      · by_cases hcond2 : cmp root hi = .gt ∨ cmp root hi = .eq
        · have hrec := ihleft hgood hil
          have hstep : trimHelpMiddle cmp lo hi (.bin s root value left right) =
              trimHelpMiddle cmp lo hi left := by
            simp [trimHelpMiddle, hcond1, hcond2]
          rw [hstep]
          refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
          · exact HolFiniteMapExact.submap_trans hrec.2.2.1
              (toFmap_left_submap_bin cmp hgood s root value left right hinv)
          · rw [hrec.2.2.2]
            exact (restrictDomain_bin_eq_left cmp hgood s root value left right
              (some lo) (some hi)
              (not_mem_restrictSet_some_upper cmp hcond2 (some lo))
              (right_not_mem_image_some_upper cmp hgood root hi right hro hcond2
                (some lo))).symm
        · have hrootGt : cmp root lo = .gt := by
            cases hc : cmp root lo with
            | lt => exact absurd (Or.inl hc) hcond1
            | eq => exact absurd (Or.inr hc) hcond1
            | gt => rfl
          have hrootLtHi : cmp root hi = .lt := by
            cases hc : cmp root hi with
            | lt => rfl
            | eq => exact absurd (Or.inr hc) hcond2
            | gt => exact absurd (Or.inl hc) hcond2
          have hstep : trimHelpMiddle cmp lo hi (.bin s root value left right) =
              .bin s root value left right := by
            simp [trimHelpMiddle, hcond1, hcond2]
          rw [hstep]
          have hrootRestrict : root ∈ restrictSet cmp (some lo) (some hi) := by
            simp [restrictSet, optionCmp, optionCmp2,
              (hgood.2.2.1 root lo).mp hrootGt, hrootLtHi]
          have hbounded : boundedRoot cmp (some lo) (some hi)
              (.bin s root value left right) := by
            intro s' k' v' l' r' hbin
            cases hbin
            exact hrootRestrict
          refine ⟨hinv, hbounded,
            HolFiniteMapExact.submap_refl _, ?_⟩
          rfl

/-- HOL `trim_thm`: trimming preserves the invariant and semantic map on the
retained bounds, stays a submap, and has a root inside the bounds.
Length note: HOL is 37 lines (2178-2214), Lean is 467 lines including the
untagged restriction, order and submap helper lemmas above and the three
trim-walk inductions (about 12.6x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "trim_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap,
      Flapjack.Misc.BalancedMap.restrictDomain])]
theorem trimThm {κ ν : Type} (tree : Map κ ν) (lk hk : Option κ)
    (cmp : κ → κ → Ordering) (premise : goodCmp cmp ∧ invariant cmp tree) :
    invariant cmp (trim cmp lk hk tree) ∧
      boundedRoot cmp lk hk (trim cmp lk hk tree) ∧
      (toFmap cmp (trim cmp lk hk tree)).submap (toFmap cmp tree) ∧
      restrictDomain cmp lk hk (toFmap cmp (trim cmp lk hk tree)) =
        restrictDomain cmp lk hk (toFmap cmp tree) := by
  obtain ⟨hgood, hinv⟩ := premise
  cases lk with
  | none =>
      cases hk with
      | none =>
          simp only [trim]
          refine ⟨hinv, ?_, HolFiniteMapExact.submap_refl _, trivial⟩
          intro s k v l r hbin
          simp [restrictSet, optionCmp, optionCmp2]
      | some hk =>
          simpa only [trim] using trimHelpLesser_correct cmp hk tree hgood hinv
  | some lk =>
      cases hk with
      | none =>
          simpa only [trim] using trimHelpGreater_correct cmp lk tree hgood hinv
      | some hk =>
          simpa only [trim] using trimHelpMiddle_correct cmp lk hk tree hgood hinv

end Flapjack.Misc.BalancedMap
