module

public import Flapjack.Misc.BalancedMap.LinkCorrect
public import Flapjack.Misc.BalancedMap.Restrict
public import Flapjack.Misc.BalancedMap.TrimCorrect

@[expose] public section

/-!
# Balanced-map `filterLt` and `filterGt` correctness

Ports `filter_lt_help_thm`, `filterLt_thm`, `filter_gt_help_thm` and
`filterGt_thm` (`balanced_mapScript.sml:2440-2545`).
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

/-- Canonical-map witness for the first `restrict_domain_union` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_restrictDomain_union_m1
    {κ ν : Type} (m1 : HolFiniteMapExact (Set κ) ν) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m1) m1.finiteSupport = m1 := by
  cases m1
  rfl

/-- Canonical-map witness for the second `restrict_domain_union` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_restrictDomain_union_m2
    {κ ν : Type} (m2 : HolFiniteMapExact (Set κ) ν) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m2) m2.finiteSupport = m2 := by
  cases m2
  rfl

/-- HOL `restrict_domain_union`: restriction distributes over left-biased union.
Length note: HOL is 7 lines (2138-2144); Lean is 12 lines plus the two
witnesses (10 lines), 22 lines total (about 3.1x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "restrict_domain_union"
  (fmap_as_finite_support_parameters := [m1, m2])]
theorem restrictDomain_union {κ ν : Type} (cmp : κ → κ → Ordering)
    (lo hi : Option κ) (m1 : HolFiniteMapExact (Set κ) ν)
    (m2 : HolFiniteMapExact (Set κ) ν) :
    restrictDomain cmp lo hi (m1.union m2) =
      (restrictDomain cmp lo hi m1).union (restrictDomain cmp lo hi m2) := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup]
  simp only [restrictDomain_lookup, HolFiniteMapExact.lookup_union]
  by_cases hq : q ∈ Set.image (keySet cmp) (restrictSet cmp lo hi)
  · simp [hq]
  · simp [hq]

/-- Canonical-map witness for the `restrict_domain_update` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_restrictDomain_update_m
    {κ ν : Type} (m : HolFiniteMapExact (Set κ) ν) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m) m.finiteSupport = m := by
  cases m
  rfl

open Classical in
/-- HOL `restrict_domain_update`: restricting a map updated at a comparator
class keeps the update only when the key class lies in the restriction set.
Length note: HOL is 17 lines (2146-2162); Lean is 37 lines plus the witness
(5 lines), 42 lines total (about 2.5x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "restrict_domain_update"
  (fmap_as_finite_support_parameters := [m])]
theorem restrictDomain_update {κ ν : Type} (cmp : κ → κ → Ordering)
    (lo hi : Option κ) (m : HolFiniteMapExact (Set κ) ν)
    (key : κ) (value : ν) (hgood : goodCmp cmp) :
    restrictDomain cmp lo hi (m.updateEq (keySet cmp key, value)) =
      if key ∈ restrictSet cmp lo hi then
        (restrictDomain cmp lo hi m).updateEq (keySet cmp key, value)
      else restrictDomain cmp lo hi m := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup]
  by_cases hqk : q = keySet cmp key
  · subst hqk
    have hmemIff : keySet cmp key ∈
        Set.image (keySet cmp) (restrictSet cmp lo hi) ↔
        key ∈ restrictSet cmp lo hi := by
      constructor
      · intro hmem
        rcases (Set.mem_image (keySet cmp) (restrictSet cmp lo hi)
          (keySet cmp key)).mp hmem with ⟨k', hk', heq⟩
        exact mem_restrictSet_of_keySet_eq cmp hgood lo hi hk' heq
      · intro hkey
        exact Set.mem_image_of_mem (keySet cmp) hkey
    by_cases hkey : key ∈ restrictSet cmp lo hi
    · have hmem := hmemIff.mpr hkey
      rw [ite_eq_left hmem, ite_eq_left hkey]
      simp [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
    · have hmem : keySet cmp key ∉
          Set.image (keySet cmp) (restrictSet cmp lo hi) := by
        intro h
        exact hkey (hmemIff.mp h)
      rw [ite_eq_right hmem, ite_eq_right hkey, restrictDomain_lookup,
        ite_eq_right hmem]
  · rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, ite_eq_right hqk]
    by_cases hkey : key ∈ restrictSet cmp lo hi
    · rw [ite_eq_left hkey, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
        ite_eq_right hqk, restrictDomain_lookup]
    · rw [ite_eq_right hkey, restrictDomain_lookup]

theorem restrictDomain_empty {κ ν : Type} (cmp : κ → κ → Ordering)
    (lo hi : Option κ) :
    restrictDomain cmp lo hi (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) ν) =
      HolFiniteMapExact.empty := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup, HolFiniteMapExact.lookup_empty]
  by_cases hq : q ∈ Set.image (keySet cmp) (restrictSet cmp lo hi)
  · simp [hq]
  · simp [hq]

theorem restrictDomain_full_upper {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (bound key : κ)
    (tree : Map κ ν) (horder : keyOrdered cmp key tree .gt)
    (hkey : cmp key bound = .lt ∨ cmp key bound = .eq) :
    restrictDomain cmp none (some bound) (toFmap cmp tree) = toFmap cmp tree := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup]
  by_cases hdef : (toFmap cmp tree).lookup q = none
  · rw [hdef]
    simp
  · have hqdef : (toFmap cmp tree).lookup q ≠ none := hdef
    obtain ⟨x, hxq⟩ := toFmapKeySet cmp q tree hqdef
    have hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp none (some bound)) := by
      rw [hxq]
      have hxdef : (toFmap cmp tree).lookup (keySet cmp x) ≠ none := by
        simpa [hxq] using hqdef
      have hgt := (keySetCmpThm cmp key x .gt hgood).mp
        ((keyOrderedToFmap cmp key tree .gt hgood).mp horder _ hxdef)
      have hxk : cmp x key = .lt := (hgood.2.2.1 key x).mp hgt
      have hxbound : cmp x bound = .lt := by
        rcases hkey with h | h
        · exact cmpLtLt hgood hxk h
        · exact cmpLtEq hgood hxk h
      refine Set.mem_image_of_mem (keySet cmp) ?_
      simp [restrictSet, optionCmp, optionCmp2, hxbound]
    rw [ite_eq_left hmem]

theorem restrictDomain_full_lower {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (bound key : κ)
    (tree : Map κ ν) (horder : keyOrdered cmp key tree .lt)
    (hkey : cmp bound key = .lt ∨ cmp bound key = .eq) :
    restrictDomain cmp (some bound) none (toFmap cmp tree) = toFmap cmp tree := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup]
  by_cases hdef : (toFmap cmp tree).lookup q = none
  · rw [hdef]
    simp
  · have hqdef : (toFmap cmp tree).lookup q ≠ none := hdef
    obtain ⟨x, hxq⟩ := toFmapKeySet cmp q tree hqdef
    have hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp (some bound) none) := by
      rw [hxq]
      have hxdef : (toFmap cmp tree).lookup (keySet cmp x) ≠ none := by
        simpa [hxq] using hqdef
      have hlt := (keySetCmpThm cmp key x .lt hgood).mp
        ((keyOrderedToFmap cmp key tree .lt hgood).mp horder _ hxdef)
      have hboundx : cmp bound x = .lt := by
        rcases hkey with h | h
        · exact cmpLtLt hgood h hlt
        · exact cmpEqLt hgood h hlt
      refine Set.mem_image_of_mem (keySet cmp) ?_
      simp [restrictSet, optionCmp, optionCmp2, hboundx]
    rw [ite_eq_left hmem]

theorem restrictDomain_none_upper {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (bound key : κ)
    (tree : Map κ ν) (horder : keyOrdered cmp key tree .lt)
    (hkey : cmp key bound = .gt ∨ cmp key bound = .eq) :
    restrictDomain cmp none (some bound) (toFmap cmp tree) =
      HolFiniteMapExact.empty := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup, HolFiniteMapExact.lookup_empty]
  by_cases hdef : (toFmap cmp tree).lookup q = none
  · simp [hdef]
  · have hqdef : (toFmap cmp tree).lookup q ≠ none := hdef
    obtain ⟨x, hxq⟩ := toFmapKeySet cmp q tree hqdef
    have hnot : q ∉ Set.image (keySet cmp) (restrictSet cmp none (some bound)) := by
      intro hmem
      have hxres : x ∈ restrictSet cmp none (some bound) :=
        mem_restrictSet_of_mem_image_keySet cmp hgood none (some bound) hmem hxq
      simp [restrictSet, optionCmp, optionCmp2] at hxres
      have hxbound : cmp x bound = .lt := hxres
      have hxdef : (toFmap cmp tree).lookup (keySet cmp x) ≠ none := by
        simpa [hxq] using hqdef
      have hkx : cmp key x = .lt := (keySetCmpThm cmp key x .lt hgood).mp
        ((keyOrderedToFmap cmp key tree .lt hgood).mp horder _ hxdef)
      have hboundx : cmp bound x = .lt := by
        rcases hkey with h | h
        · exact cmpLtLt hgood ((hgood.2.2.1 key bound).mp h) hkx
        · have hbk : cmp bound key = .eq := hgood.2.1 key bound h
          exact cmpEqLt hgood hbk hkx
      have hgt : cmp x bound = .gt := (hgood.2.2.1 x bound).mpr hboundx
      cases hxbound.symm.trans hgt
    rw [ite_eq_right hnot]

theorem restrictDomain_none_lower {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (bound key : κ)
    (tree : Map κ ν) (horder : keyOrdered cmp key tree .gt)
    (hkey : cmp key bound = .lt ∨ cmp key bound = .eq) :
    restrictDomain cmp (some bound) none (toFmap cmp tree) =
      HolFiniteMapExact.empty := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup, HolFiniteMapExact.lookup_empty]
  by_cases hdef : (toFmap cmp tree).lookup q = none
  · simp [hdef]
  · have hqdef : (toFmap cmp tree).lookup q ≠ none := hdef
    obtain ⟨x, hxq⟩ := toFmapKeySet cmp q tree hqdef
    have hnot : q ∉ Set.image (keySet cmp) (restrictSet cmp (some bound) none) := by
      intro hmem
      have hxres : x ∈ restrictSet cmp (some bound) none :=
        mem_restrictSet_of_mem_image_keySet cmp hgood (some bound) none hmem hxq
      simp [restrictSet, optionCmp, optionCmp2] at hxres
      have hboundx : cmp bound x = .lt := hxres
      have hxdef : (toFmap cmp tree).lookup (keySet cmp x) ≠ none := by
        simpa [hxq] using hqdef
      have hkx : cmp key x = .gt := (keySetCmpThm cmp key x .gt hgood).mp
        ((keyOrderedToFmap cmp key tree .gt hgood).mp horder _ hxdef)
      have hxk : cmp x key = .lt := (hgood.2.2.1 key x).mp hkx
      have hxbound : cmp x bound = .lt := by
        rcases hkey with h | h
        · exact cmpLtLt hgood hxk h
        · exact cmpLtEq hgood hxk h
      have hgt : cmp bound x = .gt := (hgood.2.2.1 bound x).mpr hxbound
      cases hboundx.symm.trans hgt
    rw [ite_eq_right hnot]

private theorem filterLtHelp_correct {κ ν : Type} (cmp : κ → κ → Ordering)
    (bound : κ) (hgood : goodCmp cmp) (tree : Map κ ν) :
    invariant cmp tree →
    invariant cmp (filterLtHelp cmp bound tree) ∧
    toFmap cmp (filterLtHelp cmp bound tree) =
      restrictDomain cmp none (some bound) (toFmap cmp tree) := by
  revert tree
  intro tree
  induction tree with
  | tip =>
      intro hinv
      constructor
      · simp [filterLtHelp, invariant]
      · simpa [filterLtHelp, toFmap] using
          (restrictDomain_empty cmp none (some bound)).symm
  | bin s root value left right ihleft ihright =>
      intro hinv
      rcases hinv with ⟨hs, hlo, hro, hb, hil, hir⟩
      cases hcmp : cmp root bound with
      | lt =>
          have ihr := ihright hir
          have hrightOrder : keyOrdered cmp root (filterLtHelp cmp bound right) .lt := by
            apply (keyOrderedToFmap cmp root _ .lt hgood).mpr
            intro q hq
            have hq' := hq
            rw [ihr.2, restrictDomain_lookup] at hq'
            by_cases hmem : q ∈ Set.image (keySet cmp)
                (restrictSet cmp none (some bound))
            · rw [ite_eq_left hmem] at hq'
              exact (keyOrderedToFmap cmp root right .lt hgood).mp hro q hq'
            · rw [ite_eq_right hmem] at hq'
              exact absurd rfl hq'
          have hlink := linkThm root value left (filterLtHelp cmp bound right) cmp
            ⟨hgood, hil, ihr.1, hlo, hrightOrder⟩
          have hrootRes : root ∈ restrictSet cmp none (some bound) := by
            simp [restrictSet, optionCmp, optionCmp2, hcmp]
          have hstep : filterLtHelp cmp bound (.bin s root value left right) =
              link root value left (filterLtHelp cmp bound right) := by
            simp [filterLtHelp, hcmp]
          rw [hstep]
          constructor
          · exact hlink.1
          · rw [hlink.2]
            have hbinMap : toFmap cmp (.bin s root value left right) =
                ((toFmap cmp left).union (toFmap cmp right)).updateEq
                  (keySet cmp root, value) := by
              simp [toFmap]
            rw [hbinMap, restrictDomain_update cmp none (some bound)
              ((toFmap cmp left).union (toFmap cmp right)) root value hgood,
              ite_eq_left hrootRes]
            rw [restrictDomain_union,
              restrictDomain_full_upper cmp hgood bound root left hlo
                (Or.inl hcmp),
              ← ihr.2]
      | eq =>
          have hbinMap : toFmap cmp (.bin s root value left right) =
              ((toFmap cmp left).union (toFmap cmp right)).updateEq
                (keySet cmp root, value) := by
            simp [toFmap]
          have hrootNotRes : root ∉ restrictSet cmp none (some bound) := by
            intro hmem
            simp [restrictSet, optionCmp, optionCmp2] at hmem
            cases hmem.symm.trans hcmp
          have hstep : filterLtHelp cmp bound (.bin s root value left right) = left := by
            simp [filterLtHelp, hcmp]
          have hleftFull : restrictDomain cmp none (some bound)
              (toFmap cmp left) = toFmap cmp left :=
            restrictDomain_full_upper cmp hgood bound root left hlo (Or.inr hcmp)
          have hrightEmpty : restrictDomain cmp none (some bound)
              (toFmap cmp right) = HolFiniteMapExact.empty :=
            restrictDomain_none_upper cmp hgood bound root right hro (Or.inr hcmp)
          rw [hstep]
          constructor
          · exact hil
          · rw [hbinMap, restrictDomain_update cmp none (some bound)
              ((toFmap cmp left).union (toFmap cmp right)) root value hgood,
              ite_eq_right hrootNotRes, restrictDomain_union, hleftFull,
              hrightEmpty]
            rw [HolFiniteMapExact.union_empty_right]
      | gt =>
          have ihl := ihleft hil
          have hrootNotRes : root ∉ restrictSet cmp none (some bound) := by
            intro hmem
            simp [restrictSet, optionCmp, optionCmp2] at hmem
            cases hmem.symm.trans hcmp
          have hrightEmpty : restrictDomain cmp none (some bound)
              (toFmap cmp right) = HolFiniteMapExact.empty := by
            apply restrictDomain_none_upper cmp hgood bound root right hro
            exact Or.inl hcmp
          have hstep : filterLtHelp cmp bound (.bin s root value left right) =
              filterLtHelp cmp bound left := by
            simp [filterLtHelp, hcmp]
          have hbinMap : toFmap cmp (.bin s root value left right) =
              ((toFmap cmp left).union (toFmap cmp right)).updateEq
                (keySet cmp root, value) := by
            simp [toFmap]
          rw [hstep]
          constructor
          · exact ihl.1
          · rw [ihl.2, hbinMap, restrictDomain_update cmp none (some bound)
              ((toFmap cmp left).union (toFmap cmp right)) root value hgood,
              ite_eq_right hrootNotRes, restrictDomain_union,
              hrightEmpty]
            rw [HolFiniteMapExact.union_empty_right]

private theorem filterGtHelp_correct {κ ν : Type} (cmp : κ → κ → Ordering)
    (bound : κ) (hgood : goodCmp cmp) (tree : Map κ ν) :
    invariant cmp tree →
    invariant cmp (filterGtHelp cmp bound tree) ∧
    toFmap cmp (filterGtHelp cmp bound tree) =
      restrictDomain cmp (some bound) none (toFmap cmp tree) := by
  revert tree
  intro tree
  induction tree with
  | tip =>
      intro hinv
      constructor
      · simp [filterGtHelp, invariant]
      · simpa [filterGtHelp, toFmap] using
          (restrictDomain_empty cmp (some bound) none).symm
  | bin s root value left right ihleft ihright =>
      intro hinv
      rcases hinv with ⟨hs, hlo, hro, hb, hil, hir⟩
      cases hcmp : cmp bound root with
      | lt =>
          have ihl := ihleft hil
          have hleftOrder : keyOrdered cmp root (filterGtHelp cmp bound left) .gt := by
            apply (keyOrderedToFmap cmp root _ .gt hgood).mpr
            intro q hq
            have hq' := hq
            rw [ihl.2, restrictDomain_lookup] at hq'
            by_cases hmem : q ∈ Set.image (keySet cmp)
                (restrictSet cmp (some bound) none)
            · rw [ite_eq_left hmem] at hq'
              exact (keyOrderedToFmap cmp root left .gt hgood).mp hlo q hq'
            · rw [ite_eq_right hmem] at hq'
              exact absurd rfl hq'
          have hlink := linkThm root value (filterGtHelp cmp bound left) right cmp
            ⟨hgood, ihl.1, hir, hleftOrder, hro⟩
          have hrootRes : root ∈ restrictSet cmp (some bound) none := by
            simp [restrictSet, optionCmp, optionCmp2, hcmp]
          have hstep : filterGtHelp cmp bound (.bin s root value left right) =
              link root value (filterGtHelp cmp bound left) right := by
            simp [filterGtHelp, hcmp]
          rw [hstep]
          constructor
          · exact hlink.1
          · rw [hlink.2]
            have hbinMap : toFmap cmp (.bin s root value left right) =
                ((toFmap cmp left).union (toFmap cmp right)).updateEq
                  (keySet cmp root, value) := by
              simp [toFmap]
            rw [hbinMap, restrictDomain_update cmp (some bound) none
              ((toFmap cmp left).union (toFmap cmp right)) root value hgood,
              ite_eq_left hrootRes]
            rw [restrictDomain_union, restrictDomain_full_lower cmp hgood bound root right hro
              (Or.inl hcmp), ← ihl.2]
      | eq =>
          have hbinMap : toFmap cmp (.bin s root value left right) =
              ((toFmap cmp left).union (toFmap cmp right)).updateEq
                (keySet cmp root, value) := by
            simp [toFmap]
          have hrootNotRes : root ∉ restrictSet cmp (some bound) none := by
            intro hmem
            simp [restrictSet, optionCmp, optionCmp2] at hmem
            cases hmem.symm.trans hcmp
          have hstep : filterGtHelp cmp bound (.bin s root value left right) = right := by
            simp [filterGtHelp, hcmp]
          have hleftEmpty : restrictDomain cmp (some bound) none
              (toFmap cmp left) = HolFiniteMapExact.empty := by
            apply restrictDomain_none_lower cmp hgood bound root left hlo
            have hrootBound : cmp root bound = .eq := hgood.2.1 bound root hcmp
            exact Or.inr hrootBound
          have hrightFull : restrictDomain cmp (some bound) none
              (toFmap cmp right) = toFmap cmp right :=
            restrictDomain_full_lower cmp hgood bound root right hro (Or.inr hcmp)
          rw [hstep]
          constructor
          · exact hir
          · rw [hbinMap, restrictDomain_update cmp (some bound) none
              ((toFmap cmp left).union (toFmap cmp right)) root value hgood,
              ite_eq_right hrootNotRes, restrictDomain_union, hleftEmpty,
              hrightFull]
            rw [HolFiniteMapExact.union_empty_left]
      | gt =>
          have ihr := ihright hir
          have hrootNotRes : root ∉ restrictSet cmp (some bound) none := by
            intro hmem
            simp [restrictSet, optionCmp, optionCmp2] at hmem
            cases hmem.symm.trans hcmp
          have hleftEmpty : restrictDomain cmp (some bound) none
              (toFmap cmp left) = HolFiniteMapExact.empty := by
            apply restrictDomain_none_lower cmp hgood bound root left hlo
            have hrootBound : cmp root bound = .lt := (hgood.2.2.1 bound root).mp hcmp
            exact Or.inl hrootBound
          have hstep : filterGtHelp cmp bound (.bin s root value left right) =
              filterGtHelp cmp bound right := by
            simp [filterGtHelp, hcmp]
          have hbinMap : toFmap cmp (.bin s root value left right) =
              ((toFmap cmp left).union (toFmap cmp right)).updateEq
                (keySet cmp root, value) := by
            simp [toFmap]
          rw [hstep]
          constructor
          · exact ihr.1
          · rw [ihr.2, hbinMap, restrictDomain_update cmp (some bound) none
              ((toFmap cmp left).union (toFmap cmp right)) root value hgood,
              ite_eq_right hrootNotRes, restrictDomain_union, hleftEmpty]
            rw [HolFiniteMapExact.union_empty_left]

/-- HOL `filter_lt_help_thm` for the lower-bound help walk.
Length note: HOL is 31 lines (2440-2470), Lean is 308 lines including the
shared helper block and filterLtHelp_correct (about 9.9x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "filter_lt_help_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap,
      Flapjack.Misc.BalancedMap.restrictDomain])]
theorem filterLtHelpThm {κ ν : Type} (cmp : κ → κ → Ordering)
    (bound : κ) (tree : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp tree) :
    invariant cmp (filterLtHelp cmp bound tree) ∧
      toFmap cmp (filterLtHelp cmp bound tree) =
        restrictDomain cmp none (some bound) (toFmap cmp tree) :=
  filterLtHelp_correct cmp bound premise.1 tree premise.2

/-- HOL `filterLt_thm`.
Length note: HOL is 19 lines (2472-2490), Lean is 338 lines including the
shared helper block, filterLtHelp proof, and filterLtThm (about 17.8x,
disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "filterLt_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap,
      Flapjack.Misc.BalancedMap.restrictDomain])]
theorem filterLtThm {κ ν : Type} (cmp : κ → κ → Ordering)
    (bound : Option κ) (tree : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp tree) :
    invariant cmp (filterLt cmp bound tree) ∧
      toFmap cmp (filterLt cmp bound tree) =
        restrictDomain cmp none bound (toFmap cmp tree) := by
  obtain ⟨hgood, hinv⟩ := premise
  cases bound with
  | none =>
      constructor
      · simpa [filterLt] using hinv
      · change toFmap cmp tree = restrictDomain cmp none none (toFmap cmp tree)
        apply HolFiniteMapExact.ext_lookup
        intro q
        rw [restrictDomain_lookup]
        by_cases hdef : (toFmap cmp tree).lookup q = none
        · rw [hdef]
          simp
        · have hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp none none) := by
            obtain ⟨x, hxq⟩ := toFmapKeySet cmp q tree hdef
            rw [hxq]
            exact Set.mem_image_of_mem (keySet cmp)
              (by simp [restrictSet, optionCmp, optionCmp2])
          rw [ite_eq_left hmem]
  | some b =>
      simpa [filterLt] using filterLtHelp_correct cmp b hgood tree hinv

/-- HOL `filter_gt_help_thm` for the upper-bound help walk.
Length note: HOL is 33 lines (2492-2524), Lean is 310 lines including the
shared helper block and filterGtHelp_correct (about 9.4x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "filter_gt_help_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap,
      Flapjack.Misc.BalancedMap.restrictDomain])]
theorem filterGtHelpThm {κ ν : Type} (cmp : κ → κ → Ordering)
    (bound : κ) (tree : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp tree) :
    invariant cmp (filterGtHelp cmp bound tree) ∧
      toFmap cmp (filterGtHelp cmp bound tree) =
        restrictDomain cmp (some bound) none (toFmap cmp tree) :=
  filterGtHelp_correct cmp bound premise.1 tree premise.2

/-- HOL `filterGt_thm`.
Length note: HOL is 20 lines (2526-2545), Lean is 357 lines including the
shared helpers and filterGt proof (about 17.9x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "filterGt_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap,
      Flapjack.Misc.BalancedMap.restrictDomain])]
theorem filterGtThm {κ ν : Type} (cmp : κ → κ → Ordering)
    (bound : Option κ) (tree : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp tree) :
    invariant cmp (filterGt cmp bound tree) ∧
      toFmap cmp (filterGt cmp bound tree) =
        restrictDomain cmp bound none (toFmap cmp tree) := by
  obtain ⟨hgood, hinv⟩ := premise
  cases bound with
  | none =>
      constructor
      · simpa [filterGt] using hinv
      · change toFmap cmp tree = restrictDomain cmp none none (toFmap cmp tree)
        apply HolFiniteMapExact.ext_lookup
        intro q
        rw [restrictDomain_lookup]
        by_cases hdef : (toFmap cmp tree).lookup q = none
        · rw [hdef]
          simp
        · have hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp none none) := by
            obtain ⟨x, hxq⟩ := toFmapKeySet cmp q tree hdef
            rw [hxq]
            exact Set.mem_image_of_mem (keySet cmp)
              (by simp [restrictSet, optionCmp, optionCmp2])
          rw [ite_eq_left hmem]
  | some b =>
      simpa [filterGt] using filterGtHelp_correct cmp b hgood tree hinv

end Flapjack.Misc.BalancedMap
