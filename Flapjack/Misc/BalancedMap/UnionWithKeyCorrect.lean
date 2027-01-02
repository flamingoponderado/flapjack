module

public import Flapjack.Misc.BalancedMap.UnionCorrect
public import Flapjack.Misc.BalancedMap.Choice
public import Flapjack.FiniteMap.DiffExact

@[expose] public section

/-!
# Balanced-map `hedgeUnionWithKey` correctness with HOL's `CHOICE`

These are the `CHOICE`-using balanced-map theorems in
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml`
(`hedgeUnionWithKey_thm`, `unionWithKey_thm`, `unionWith_thm`,
`lookup_unionWithKey`, `lookup_unionWith`).  HOL's `CHOICE` is total on every
HOL type; in Lean we render it by `holChoice` (`Classical.epsilon`).
Because that rendering is not covered by an approved qualifier, the theorems
remain untagged pending review.  Their statements otherwise match HOL.
-/

namespace Flapjack.Misc.BalancedMap

open FiniteMap.Comparison
open Flapjack.HolFiniteMapExact

private theorem holChoice_keySet_class {κ ν : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp)
    (f : κ → ν → ν → ν)
    (hresp : ∀ k1 k2 x y, cmp k1 k2 = .eq → f k1 x y = f k2 x y)
    (k1 k2 : κ) (hkey : keySet cmp k1 = keySet cmp k2) (x y : ν) :
    f (holChoice (keySet cmp k1)) x y = f k2 x y := by
  have hmem : holChoice (keySet cmp k1) ∈ keySet cmp k1 :=
    holChoice_mem (keySet cmp k1) ⟨k1, (keySetEquiv cmp hgood).1 k1⟩
  have hmem2 : holChoice (keySet cmp k1) ∈ keySet cmp k2 := by
    rw [← hkey]
    exact hmem
  exact hresp (holChoice (keySet cmp k1)) k2 x y (hgood.2.1 k2 _ hmem2)

private theorem lookup_none_of_keyOrdered_right {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp)
    (kx : κ) (r : Map κ ν) (horder : keyOrdered cmp kx r .lt)
    (q : Set κ) (y : κ) (hyq : q = keySet cmp y) (hykx : cmp y kx = .lt) :
    (toFmap cmp r).lookup q = none := by
  by_contra hdef
  have hk := (keyOrderedToFmap cmp kx r .lt hgood).mp horder q hdef
  rw [hyq] at hk
  have hc := (keySetCmpThm cmp kx y .lt hgood).mp hk
  have hcyx : cmp kx y = .gt := (hgood.2.2.1 kx y).mpr hykx
  cases hc.symm.trans hcyx

private theorem lookup_none_of_keyOrdered_left {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp)
    (kx : κ) (l : Map κ ν) (horder : keyOrdered cmp kx l .gt)
    (q : Set κ) (y : κ) (hyq : q = keySet cmp y) (hkxy : cmp kx y = .lt) :
    (toFmap cmp l).lookup q = none := by
  by_contra hdef
  have hk := (keyOrderedToFmap cmp kx l .gt hgood).mp horder q hdef
  rw [hyq] at hk
  have hc := (keySetCmpThm cmp kx y .gt hgood).mp hk
  cases hc.symm.trans hkxy

private theorem fmerge_restrict_split_agree {κ ν : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp)
    (blo bhi : Option κ) (kx : κ) (s : Nat) (x : ν)
    (l r t2 : Map κ ν) (hroot : kx ∈ restrictSet cmp blo bhi)
    (hinv1 : invariant cmp (.bin s kx x l r))
    (F : Set κ → ν → ν → ν) :
    ∀ q, q ≠ keySet cmp kx →
      (restrictDomain cmp blo bhi
        (fmergeWithKey F ((toFmap cmp l).union (toFmap cmp r))
          (toFmap cmp t2))).lookup q =
      ((fmergeWithKey F (restrictDomain cmp blo (some kx) (toFmap cmp l))
          (restrictDomain cmp blo (some kx) (toFmap cmp t2))).union
        (fmergeWithKey F (restrictDomain cmp (some kx) bhi (toFmap cmp r))
          (restrictDomain cmp (some kx) bhi (toFmap cmp t2)))).lookup q := by
  intro q hqne
  rcases hinv1 with ⟨_hs, hlo1, hro1, _hb, _hil1, _hir1⟩
  rw [restrictDomain_fmergeWithKey]
  by_cases hqfull : q ∈ Set.image (keySet cmp) (restrictSet cmp blo bhi)
  · rcases (Set.mem_image _ _ _).mp hqfull with ⟨y, hy, hyq⟩
    have hneqK : keySet cmp y ≠ keySet cmp kx := by
      intro heq
      apply hqne
      rw [← hyq]
      exact heq
    have hside := mem_restrictSet_side cmp hgood blo bhi hy hneqK
    have hRallT2 : (restrictDomain cmp blo bhi (toFmap cmp t2)).lookup q =
        (toFmap cmp t2).lookup q := by
      rw [restrictDomain_lookup, ite_eq_left hqfull]
    rcases hside with hyL | hyR
    · have hykx : cmp y kx = .lt := by
        have h := hyL
        simp only [restrictSet, Set.mem_ofPred_eq, optionCmp2] at h
        exact h.2
      have hrNone := lookup_none_of_keyOrdered_right cmp hgood kx r hro1 q y hyq.symm hykx
      have hRallU : (restrictDomain cmp blo bhi
          ((toFmap cmp l).union (toFmap cmp r))).lookup q =
          (toFmap cmp l).lookup q := by
        rw [restrictDomain_union, HolFiniteMapExact.lookup_union,
          restrictDomain_lookup, ite_eq_left hqfull,
          restrictDomain_lookup, ite_eq_left hqfull, hrNone]
        cases (toFmap cmp l).lookup q with
        | none => rfl
        | some v' => rfl
      have hqLo : q ∈ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) := by
        rw [← hyq]
        exact Set.mem_image_of_mem _ hyL
      have hqHiNot : q ∉ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) := by
        intro hmem
        exact image_restrictSet_inter_empty cmp hgood blo bhi kx q hqLo hmem
      have hLoL : (restrictDomain cmp blo (some kx) (toFmap cmp l)).lookup q =
          (toFmap cmp l).lookup q := by
        rw [restrictDomain_lookup, ite_eq_left hqLo]
      have hLoT2 : (restrictDomain cmp blo (some kx) (toFmap cmp t2)).lookup q =
          (toFmap cmp t2).lookup q := by
        rw [restrictDomain_lookup, ite_eq_left hqLo]
      have hHiR : (restrictDomain cmp (some kx) bhi (toFmap cmp r)).lookup q =
          none := by
        rw [restrictDomain_lookup, ite_eq_right hqHiNot]
      have hHiT2 : (restrictDomain cmp (some kx) bhi (toFmap cmp t2)).lookup q =
          none := by
        rw [restrictDomain_lookup, ite_eq_right hqHiNot]
      rw [HolFiniteMapExact.lookup_union]
      simp only [HolFiniteMapExact.flookupFmergeWithKey]
      rw [hRallU, hRallT2, hLoL, hLoT2, hHiR, hHiT2]
      cases (toFmap cmp l).lookup q with
      | none =>
          cases (toFmap cmp t2).lookup q with
          | none => rfl
          | some v => rfl
      | some v =>
          cases (toFmap cmp t2).lookup q with
          | none => rfl
          | some w => rfl
    · have hkxy : cmp kx y = .lt := by
        have h := hyR
        simp only [restrictSet, Set.mem_ofPred_eq, optionCmp] at h
        exact h.1
      have hlNone := lookup_none_of_keyOrdered_left cmp hgood kx l hlo1 q y hyq.symm hkxy
      have hRallU : (restrictDomain cmp blo bhi
          ((toFmap cmp l).union (toFmap cmp r))).lookup q =
          (toFmap cmp r).lookup q := by
        rw [restrictDomain_union, HolFiniteMapExact.lookup_union,
          restrictDomain_lookup, ite_eq_left hqfull,
          restrictDomain_lookup, ite_eq_left hqfull, hlNone]
      have hqHi : q ∈ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) := by
        rw [← hyq]
        exact Set.mem_image_of_mem _ hyR
      have hqLoNot : q ∉ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) := by
        intro hmem
        exact image_restrictSet_inter_empty cmp hgood blo bhi kx q hmem hqHi
      have hHiR : (restrictDomain cmp (some kx) bhi (toFmap cmp r)).lookup q =
          (toFmap cmp r).lookup q := by
        rw [restrictDomain_lookup, ite_eq_left hqHi]
      have hHiT2 : (restrictDomain cmp (some kx) bhi (toFmap cmp t2)).lookup q =
          (toFmap cmp t2).lookup q := by
        rw [restrictDomain_lookup, ite_eq_left hqHi]
      have hLoL : (restrictDomain cmp blo (some kx) (toFmap cmp l)).lookup q =
          none := by
        rw [restrictDomain_lookup, ite_eq_right hqLoNot]
      have hLoT2 : (restrictDomain cmp blo (some kx) (toFmap cmp t2)).lookup q =
          none := by
        rw [restrictDomain_lookup, ite_eq_right hqLoNot]
      rw [HolFiniteMapExact.lookup_union]
      simp only [HolFiniteMapExact.flookupFmergeWithKey]
      rw [hRallU, hRallT2, hLoL, hLoT2, hHiR, hHiT2]
  · have hqLoNot : q ∉ Set.image (keySet cmp) (restrictSet cmp blo (some kx)) := by
      intro hmem
      rcases (Set.mem_image _ _ _).mp hmem with ⟨y, hy, hyq⟩
      apply hqfull
      rw [← hyq]
      exact Set.mem_image_of_mem _ (restrictSet_left_subset_of_mem cmp hgood blo bhi hroot hy)
    have hqHiNot : q ∉ Set.image (keySet cmp) (restrictSet cmp (some kx) bhi) := by
      intro hmem
      rcases (Set.mem_image _ _ _).mp hmem with ⟨y, hy, hyq⟩
      apply hqfull
      rw [← hyq]
      exact Set.mem_image_of_mem _ (restrictSet_right_subset_of_mem cmp hgood blo bhi hroot hy)
    simp only [HolFiniteMapExact.flookupFmergeWithKey,
      HolFiniteMapExact.lookup_union, restrictDomain_lookup,
      hqfull, hqLoNot, hqHiNot, ite_false]

private theorem restrictDomain_none_none_fmerge {κ ν : Type}
    (cmp : κ → κ → Ordering) (F : Set κ → ν → ν → ν)
    (m1 m2 : HolFiniteMapExact (Set κ) ν)
    (hm1 : ∀ q, m1.lookup q ≠ none →
      q ∈ Set.image (keySet cmp) (restrictSet cmp none none))
    (hm2 : ∀ q, m2.lookup q ≠ none →
      q ∈ Set.image (keySet cmp) (restrictSet cmp none none)) :
    restrictDomain cmp none none (fmergeWithKey F m1 m2) =
      fmergeWithKey F m1 m2 := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  rw [restrictDomain_lookup]
  by_cases hdef : (fmergeWithKey F m1 m2).lookup q = none
  · rw [hdef]
    simp
  · have hmem : q ∈ Set.image (keySet cmp) (restrictSet cmp none none) := by
      have hq : (fmergeWithKey F m1 m2).lookup q ≠ none := hdef
      rw [HolFiniteMapExact.flookupFmergeWithKey] at hq
      cases h1 : m1.lookup q with
      | some v => exact hm1 q (by simp [h1])
      | none =>
          cases h2 : m2.lookup q with
          | some v => exact hm2 q (by simp [h2])
          | none => simp [h1, h2] at hq
    rw [ite_eq_left hmem]

/-- HOL `hedgeUnionWithKey_thm` with `CHOICE` rendered by `holChoice`
    (`Classical.epsilon`).  This port is UNTAGGED because no approved qualifier
    records the `CHOICE` rendering; the statement otherwise matches HOL.
    Length note: HOL is 124 lines (2868-2991); Lean is 201 lines plus the
    shared helper block (about 330 lines total, about 2.7x, disclosed). -/
theorem hedgeUnionWithKeyThm {κ ν : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (f : κ → ν → ν → ν)
    (blo bhi : Option κ) (t1 t2 : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2 ∧
      boundedAll cmp blo bhi t1 ∧ boundedRoot cmp blo bhi t2 ∧
      (∀ k1 k2 x y, cmp k1 k2 = .eq → f k1 x y = f k2 x y)) :
    invariant cmp (hedgeUnionWithKey cmp f blo bhi t1 t2) ∧
      toFmap cmp (hedgeUnionWithKey cmp f blo bhi t1 t2) =
        restrictDomain cmp blo bhi
          (fmergeWithKey (fun ks a b => f (holChoice ks) a b)
            (toFmap cmp t1) (toFmap cmp t2)) := by
  classical
  let F : Set κ → ν → ν → ν := fun ks a b => f (holChoice ks) a b
  refine (hedgeUnionWithKey.induct cmp f (fun blo bhi t1 t2 =>
      (goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2 ∧
        boundedAll cmp blo bhi t1 ∧ boundedRoot cmp blo bhi t2 ∧
        (∀ k1 k2 x y, cmp k1 k2 = .eq → f k1 x y = f k2 x y)) →
      invariant cmp (hedgeUnionWithKey cmp f blo bhi t1 t2) ∧
        toFmap cmp (hedgeUnionWithKey cmp f blo bhi t1 t2) =
          restrictDomain cmp blo bhi (fmergeWithKey F (toFmap cmp t1) (toFmap cmp t2)))
    ?_ ?_ ?_) blo bhi t1 t2 premise
  · intro blo bhi t1 premise
    rw [hedgeUnionWithKey.eq_1]
    rcases premise with ⟨hgood, hinv1, _hinv2, hbounded1, _hbounded2, _hresp⟩
    have htip : toFmap cmp (.tip : Map κ ν) = HolFiniteMapExact.empty := rfl
    have hFempty : fmergeWithKey F (toFmap cmp t1)
        (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) ν) = toFmap cmp t1 :=
      (fmergeWithKey_empty F (toFmap cmp t1) (toFmap cmp t1)).2
    rw [htip, hFempty]
    exact ⟨hinv1, (boundedRestrictId t1 cmp blo bhi ⟨hgood, hbounded1⟩).symm⟩
  · intro blo bhi cachedSize kx x l r premise
    rw [hedgeUnionWithKey.eq_2]
    rcases premise with ⟨hgood, _hinv1, hinv2, _hbounded1, hbounded2, _hresp⟩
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
    have hFempty : fmergeWithKey F
        (HolFiniteMapExact.empty : HolFiniteMapExact (Set κ) ν)
        (toFmap cmp (.bin cachedSize kx x l r)) =
        toFmap cmp (.bin cachedSize kx x l r) :=
      (fmergeWithKey_empty F (toFmap cmp (.bin cachedSize kx x l r))
        (toFmap cmp (.bin cachedSize kx x l r))).1
    rw [hTip, hFempty]
    have hT2 : toFmap cmp (.bin cachedSize kx x l r) =
        ((toFmap cmp l).union (toFmap cmp r)).updateEq
          (keySet cmp kx, x) := by simp [toFmap]
    have hExt := restrictDomain_extend cmp cachedSize kx x l r blo bhi
      ⟨hgood, hinv2bin, hroot⟩
    have hLnone := restrictDomain_upper_none_eq_some cmp hgood blo kx l hlo2
    have hRnone := restrictDomain_lower_none_eq_some cmp hgood bhi kx r hro2
    rw [hT2, restrictDomain_update cmp hgood blo bhi _ kx x, ite_eq_left hroot,
      restrictDomain_union cmp blo bhi _ _,
      hLnone, hExt.1, hRnone, hExt.2]
  · intro blo bhi cachedSize kx x l r t2 hne ihl ihr premise
    have hstep : hedgeUnionWithKey cmp f blo bhi (.bin cachedSize kx x l r) t2 =
        link kx
          (match lookup cmp kx t2 with
            | none => x
            | some y => f kx x y)
          (hedgeUnionWithKey cmp f blo (some kx) l
            (trim cmp blo (some kx) t2))
          (hedgeUnionWithKey cmp f (some kx) bhi r
            (trim cmp (some kx) bhi t2)) :=
      hedgeUnionWithKey.eq_3 cmp f blo bhi t2 cachedSize kx x l r hne
    rw [hstep]
    rcases premise with ⟨hgood, hinv1, hinv2, hbounded1, hbounded2, hresp⟩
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
      have hL := ihl ⟨hgood, hil1, hinvTrimL, hshrinkL, hboundTrimL, hresp⟩
      have hR := ihr ⟨hgood, hir1, hinvTrimR, hshrinkR, hboundTrimR, hresp⟩
      obtain ⟨hinvL, hmapL⟩ := hL
      obtain ⟨hinvR, hmapR⟩ := hR
      have horderL := keyOrdered_of_restrictDomain_upper cmp hgood blo kx
        (hedgeUnionWithKey cmp f blo (some kx) l
          (trim cmp blo (some kx) (.bin cachedSize2 ky y ly ry)))
        (fmergeWithKey F (toFmap cmp l)
          (toFmap cmp (trim cmp blo (some kx) (.bin cachedSize2 ky y ly ry))))
        hmapL
      have horderR := keyOrdered_of_restrictDomain_lower cmp hgood bhi kx
        (hedgeUnionWithKey cmp f (some kx) bhi r
          (trim cmp (some kx) bhi (.bin cachedSize2 ky y ly ry)))
        (fmergeWithKey F (toFmap cmp r)
          (toFmap cmp (trim cmp (some kx) bhi (.bin cachedSize2 ky y ly ry))))
        hmapR
      let newx : ν := match lookup cmp kx (.bin cachedSize2 ky y ly ry) with
        | none => x
        | some y' => f kx x y'
      have hlink := linkThm kx newx
        (hedgeUnionWithKey cmp f blo (some kx) l
          (trim cmp blo (some kx) (.bin cachedSize2 ky y ly ry)))
        (hedgeUnionWithKey cmp f (some kx) bhi r
          (trim cmp (some kx) bhi (.bin cachedSize2 ky y ly ry)))
        cmp ⟨hgood, hinvL, hinvR, horderL, horderR⟩
      have hmapL' : toFmap cmp
          (hedgeUnionWithKey cmp f blo (some kx) l
            (trim cmp blo (some kx) (.bin cachedSize2 ky y ly ry))) =
          fmergeWithKey F
            (restrictDomain cmp blo (some kx) (toFmap cmp l))
            (restrictDomain cmp blo (some kx)
              (toFmap cmp (.bin cachedSize2 ky y ly ry))) := by
        rw [hmapL, restrictDomain_fmergeWithKey, hrestrTrimL]
      have hmapR' : toFmap cmp
          (hedgeUnionWithKey cmp f (some kx) bhi r
            (trim cmp (some kx) bhi (.bin cachedSize2 ky y ly ry))) =
          fmergeWithKey F
            (restrictDomain cmp (some kx) bhi (toFmap cmp r))
            (restrictDomain cmp (some kx) bhi
              (toFmap cmp (.bin cachedSize2 ky y ly ry))) := by
        rw [hmapR, restrictDomain_fmergeWithKey, hrestrTrimR]
      have hnewxVal :
          (match (toFmap cmp (.bin cachedSize2 ky y ly ry)).lookup
              (keySet cmp kx) with
            | none => x
            | some v => F (keySet cmp kx) x v) =
            (match lookup cmp kx (.bin cachedSize2 ky y ly ry) with
              | none => x
              | some v => f kx x v) := by
        rw [lookupThm cmp kx (.bin cachedSize2 ky y ly ry) ⟨hgood, hinv2bin⟩]
        cases hv : (toFmap cmp (.bin cachedSize2 ky y ly ry)).lookup
            (keySet cmp kx) with
        | none => rfl
        | some v =>
            have hc := holChoice_keySet_class cmp hgood f hresp kx kx rfl x v
            simpa [F] using hc
      have hFU : fmergeWithKey F
          (toFmap cmp (.bin cachedSize kx x l r))
          (toFmap cmp (.bin cachedSize2 ky y ly ry)) =
          (fmergeWithKey F
            ((toFmap cmp l).union (toFmap cmp r))
            (toFmap cmp (.bin cachedSize2 ky y ly ry))).updateEq
              (keySet cmp kx,
                match (toFmap cmp (.bin cachedSize2 ky y ly ry)).lookup
                  (keySet cmp kx) with
                | none => x
                | some v => F (keySet cmp kx) x v) := by
        have hT1 : toFmap cmp (.bin cachedSize kx x l r) =
            ((toFmap cmp l).union (toFmap cmp r)).updateEq
              (keySet cmp kx, x) := by simp [toFmap]
        rw [hT1, fmergeWithKey_fupdate]
        rfl
      have hRallUpdate : restrictDomain cmp blo bhi
          (fmergeWithKey F
            (toFmap cmp (.bin cachedSize kx x l r))
            (toFmap cmp (.bin cachedSize2 ky y ly ry))) =
          ((restrictDomain cmp blo bhi
            (fmergeWithKey F
              ((toFmap cmp l).union (toFmap cmp r))
              (toFmap cmp (.bin cachedSize2 ky y ly ry)))).updateEq
                (keySet cmp kx, newx)) := by
        rw [hFU]
        rw [restrictDomain_update cmp hgood blo bhi _ kx _]
        rw [ite_eq_left hroot1]
        rw [hnewxVal]
      have hsplit := fmerge_restrict_split_agree cmp hgood blo bhi kx cachedSize x
        l r (.bin cachedSize2 ky y ly ry) hroot1 hinv1bin F
      refine ⟨hlink.1, ?_⟩
      rw [hlink.2, hmapL', hmapR', hRallUpdate]
      apply HolFiniteMapExact.ext_lookup
      intro q
      rw [HolFiniteMapExact.lookup_updateEq, HolFiniteMapExact.lookup_updateEq,
        FUPDATE_HOL, FUPDATE_HOL]
      by_cases hq : q = keySet cmp kx
      · subst hq
        simp
      · rw [ite_eq_right hq, ite_eq_right hq]
        rw [hsplit q hq]

/-- HOL `unionWithKey_thm` (UNTAGGED: the proof uses the unapproved
    `holChoice` rendering of `CHOICE`; the statement otherwise matches HOL).
    Length note: HOL is 22 lines (2993-3014); Lean is 59 lines (about 2.7x,
    disclosed over 2x). -/
theorem unionWithKey_thm {κ ν : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (f : κ → ν → ν → ν) (t1 t2 : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2 ∧
      (∀ k1 k2 x y, cmp k1 k2 = .eq → f k1 x y = f k2 x y)) :
    invariant cmp (unionWithKey cmp f t1 t2) ∧
      toFmap cmp (unionWithKey cmp f t1 t2) =
        fmergeWithKey (fun ks a b => f (holChoice ks) a b)
          (toFmap cmp t1) (toFmap cmp t2) := by
  classical
  rcases premise with ⟨hgood, hinv1, hinv2, hresp⟩
  let F : Set κ → ν → ν → ν := fun ks a b => f (holChoice ks) a b
  cases t1 with
  | tip =>
      have hF : fmergeWithKey F (toFmap cmp (.tip : Map κ ν)) (toFmap cmp t2) =
          toFmap cmp t2 := by
        rw [show toFmap cmp (.tip : Map κ ν) = HolFiniteMapExact.empty from rfl]
        exact (fmergeWithKey_empty F (toFmap cmp t2) (toFmap cmp t2)).1
      refine ⟨hinv2, ?_⟩
      change toFmap cmp t2 =
        fmergeWithKey F (toFmap cmp (.tip : Map κ ν)) (toFmap cmp t2)
      rw [hF]
  | bin cachedSize kx x l r =>
      cases t2 with
      | tip =>
          have hF : fmergeWithKey F
              (toFmap cmp (.bin cachedSize kx x l r))
              (toFmap cmp (.tip : Map κ ν)) =
              toFmap cmp (.bin cachedSize kx x l r) := by
            rw [show toFmap cmp (.tip : Map κ ν) = HolFiniteMapExact.empty from rfl]
            exact (fmergeWithKey_empty F
              (toFmap cmp (.bin cachedSize kx x l r))
              (toFmap cmp (.bin cachedSize kx x l r))).2
          refine ⟨hinv1, ?_⟩
          change toFmap cmp (.bin cachedSize kx x l r) =
            fmergeWithKey F (toFmap cmp (.bin cachedSize kx x l r))
              (toFmap cmp (.tip : Map κ ν))
          rw [hF]
      | bin cachedSize2 ky y ly ry =>
          have hdomT : ∀ (t : Map κ ν) (q : Set κ),
              (toFmap cmp t).lookup q ≠ none →
                q ∈ Set.image (keySet cmp) (restrictSet cmp none none) := by
            intro t q hq
            obtain ⟨y', hy'⟩ := toFmapKeySet cmp q t hq
            rw [hy']
            exact Set.mem_image_of_mem _
              (by simp [restrictSet, optionCmp, optionCmp2])
          obtain ⟨hinvH, hmapH⟩ := hedgeUnionWithKeyThm cmp f none none
            (.bin cachedSize kx x l r) (.bin cachedSize2 ky y ly ry)
            ⟨hgood, hinv1, hinv2, boundedAll_none cmp _, boundedRoot_none_none cmp _,
              hresp⟩
          refine ⟨hinvH, ?_⟩
          change toFmap cmp
            (hedgeUnionWithKey cmp f none none (.bin cachedSize kx x l r)
              (.bin cachedSize2 ky y ly ry)) =
            fmergeWithKey F (toFmap cmp (.bin cachedSize kx x l r))
              (toFmap cmp (.bin cachedSize2 ky y ly ry))
          rw [hmapH]
          exact restrictDomain_none_none_fmerge cmp F _ _
            (hdomT _) (hdomT _)

/-- HOL `unionWith_thm` (UNTAGGED because its proof reduces to the
    `holChoice`-rendered `unionWithKey_thm`; the statement matches HOL). -/
theorem unionWith_thm {κ ν : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (f : ν → ν → ν) (t1 t2 : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2) :
    invariant cmp (unionWith cmp f t1 t2) ∧
      toFmap cmp (unionWith cmp f t1 t2) =
        fmergeWithKey (fun _ a b => f a b)
          (toFmap cmp t1) (toFmap cmp t2) := by
  rcases premise with ⟨hgood, hinv1, hinv2⟩
  have h := unionWithKey_thm cmp (fun _ a b => f a b) t1 t2
    ⟨hgood, hinv1, hinv2, fun _ _ _ _ _ => rfl⟩
  simpa [unionWith] using h

/-- HOL `lookup_unionWithKey` (UNTAGGED: the proof uses the unapproved
    `holChoice` rendering of `CHOICE`; the statement matches HOL). -/
theorem lookup_unionWithKey {κ ν : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (t1 t2 : Map κ ν) (f : κ → ν → ν → ν) (k : κ)
    (premise : goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2 ∧
      (∀ k1 k2 x y, cmp k1 k2 = .eq → f k1 x y = f k2 x y)) :
    lookup cmp k (unionWithKey cmp f t1 t2) =
      match lookup cmp k t1 with
      | none => lookup cmp k t2
      | some v1 =>
          match lookup cmp k t2 with
          | none => some v1
          | some v2 => some (f k v1 v2) := by
  rcases premise with ⟨hgood, hinv1, hinv2, hresp⟩
  have huw := unionWithKey_thm cmp f t1 t2 ⟨hgood, hinv1, hinv2, hresp⟩
  rw [lookupThm cmp k (unionWithKey cmp f t1 t2) ⟨hgood, huw.1⟩]
  rw [huw.2, HolFiniteMapExact.flookupFmergeWithKey]
  rw [← lookupThm cmp k t1 ⟨hgood, hinv1⟩,
    ← lookupThm cmp k t2 ⟨hgood, hinv2⟩]
  cases h1 : lookup cmp k t1 with
  | none => simp
  | some v1 =>
      cases h2 : lookup cmp k t2 with
      | none => simp
      | some v2 =>
          simp only
          have hc := holChoice_keySet_class cmp hgood f hresp k k rfl v1 v2
          exact congrArg some hc

/-- HOL `lookup_unionWith` (UNTAGGED because its proof reduces to the
    `holChoice`-rendered `lookup_unionWithKey`; the statement matches HOL). -/
theorem lookup_unionWith {κ ν : Type} [Nonempty κ]
    (cmp : κ → κ → Ordering) (t1 t2 : Map κ ν) (k : κ) (f : ν → ν → ν)
    (premise : goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2) :
    lookup cmp k (unionWith cmp f t1 t2) =
      match lookup cmp k t1 with
      | none => lookup cmp k t2
      | some v1 =>
          match lookup cmp k t2 with
          | none => some v1
          | some v2 => some (f v1 v2) := by
  rcases premise with ⟨hgood, hinv1, hinv2⟩
  have h := lookup_unionWithKey cmp t1 t2 (fun _ a b => f a b) k
    ⟨hgood, hinv1, hinv2, fun _ _ _ _ _ => rfl⟩
  simpa [unionWith] using h

end Flapjack.Misc.BalancedMap
