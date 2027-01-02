module

public import Flapjack.Misc.BalancedMap.CompareSubmap
public import Flapjack.Misc.BalancedMap.LinkCorrect
public import Flapjack.Misc.BalancedMap.LookupSemantics
public import Flapjack.Misc.BalancedMap.DeleteCorrect.Infrastructure
public import Flapjack.Misc.BalancedMap.OrderTrans
public import Flapjack.Misc.BalancedMap.CardinalityCorrect
public import Flapjack.FiniteMap.AlistExact.Union
public import Flapjack.FiniteMap.FunionFupdateExact
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Balanced-map splitLookup and submap correctness

Ports `splitLookup_thm`, `submap'_thm`, `isSubmapOfBy_thm` and
`isSubmapOf_thm` from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:3612-3876`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison
open Flapjack.HolFiniteMapExact

private theorem cmp_congr_left {κ : Type} {cmp : κ → κ → Ordering} (hgood : goodCmp cmp)
    {a b x : κ} (hab : cmp a b = .eq) : cmp a x = cmp b x := by
  rcases hgood with ⟨_, hsym, hswap, heqLt, hltEq, heqEq, _⟩
  have hba : cmp b a = .eq := hsym a b hab
  cases h : cmp a x with
  | eq => exact (heqEq b a x ⟨hba, h⟩).symm
  | lt => exact (heqLt b a x ⟨hba, h⟩).symm
  | gt =>
    have hxa : cmp x a = .lt := (hswap a x).mp h
    have hxb : cmp x b = .lt := hltEq x a b ⟨hxa, hab⟩
    exact ((hswap b x).mpr hxb).symm

private theorem keyOrdered_cmp_eq {κ ν : Type} (cmp : κ → κ → Ordering)
    (hgood : goodCmp cmp) {a b : κ} (hab : cmp a b = .eq)
    (tree : Map κ ν) (result : Ordering) :
    keyOrdered cmp a tree result ↔ keyOrdered cmp b tree result := by
  have hpoint : ∀ x, cmp a x = cmp b x := fun x => cmp_congr_left hgood hab
  constructor
  · intro h
    apply (keyOrderedToFmap cmp b tree result hgood).mpr
    intro keys hkeys
    have hka := (keyOrderedToFmap cmp a tree result hgood).mp h keys hkeys
    intro query hmem
    rw [← hpoint query]
    exact hka query hmem
  · intro h
    apply (keyOrderedToFmap cmp a tree result hgood).mpr
    intro keys hkeys
    have hkb := (keyOrderedToFmap cmp b tree result hgood).mp h keys hkeys
    intro query hmem
    rw [hpoint query]
    exact hkb query hmem

private theorem keyOrdered_of_toFmap_subset {κ ν : Type}
    (cmp : κ → κ → Ordering) (key : κ) (tree target : Map κ ν)
    (result : Ordering) (hgood : goodCmp cmp)
    (horder : keyOrdered cmp key tree result)
    (hsub : ∀ q, (toFmap cmp target).lookup q ≠ none →
      (toFmap cmp tree).lookup q ≠ none) :
    keyOrdered cmp key target result := by
  apply (keyOrderedToFmap cmp key target result hgood).mpr
  intro q hq
  exact (keyOrderedToFmap cmp key tree result hgood).mp horder q (hsub q hq)

private theorem lookup_ne_none_of_union_left {α β : Type}
    (left right : HolFiniteMapExact α β) {q : α}
    (h : left.lookup q ≠ none) : (left.union right).lookup q ≠ none := by
  rw [HolFiniteMapExact.lookup_union]
  cases hl : left.lookup q with
  | none => exact absurd hl h
  | some value => simp

private theorem lookup_ne_none_of_union_right {α β : Type}
    (left right : HolFiniteMapExact α β) {q : α}
    (h : right.lookup q ≠ none) : (left.union right).lookup q ≠ none := by
  rw [HolFiniteMapExact.lookup_union]
  cases hl : left.lookup q with
  | none => simpa [hl] using h
  | some value => simp

private theorem lookup_ne_none_of_update {α β : Type} [DecidableEq α]
    (map : HolFiniteMapExact α β) (key : α) (value : β) {q : α}
    (h : map.lookup q ≠ none) :
    (map.updateEq (key, value)).lookup q ≠ none := by
  rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
  by_cases hq : q = key
  · simp [hq]
  · simpa [hq] using h

private theorem lookup_ne_none_of_case_map_left {α β : Type} [DecidableEq α]
    (left right : HolFiniteMapExact α β) (key : α) (value : Option β)
    (target : HolFiniteMapExact α β)
    (hmap : target = match value with
      | none => left.union right
      | some found => (left.union right).updateEq (key, found))
    {q : α} (hq : left.lookup q ≠ none) : target.lookup q ≠ none := by
  rw [hmap]
  cases value with
  | none => exact lookup_ne_none_of_union_left left right hq
  | some found =>
    exact lookup_ne_none_of_update (left.union right) key found
      (lookup_ne_none_of_union_left left right hq)

private theorem lookup_ne_none_of_case_map_right {α β : Type} [DecidableEq α]
    (left right : HolFiniteMapExact α β) (key : α) (value : Option β)
    (target : HolFiniteMapExact α β)
    (hmap : target = match value with
      | none => left.union right
      | some found => (left.union right).updateEq (key, found))
    {q : α} (hq : right.lookup q ≠ none) : target.lookup q ≠ none := by
  rw [hmap]
  cases value with
  | none => exact lookup_ne_none_of_union_right left right hq
  | some found =>
    exact lookup_ne_none_of_update (left.union right) key found
      (lookup_ne_none_of_union_right left right hq)

private theorem update_union_of_absent {α β : Type} [DecidableEq α]
    (left mid : HolFiniteMapExact α β) (key : α) (value : β)
    (h : key ∉ left.domain) :
    (left.union mid).updateEq (key, value) =
      left.union (mid.updateEq (key, value)) := by
  rw [HolFiniteMapExact.funionFupdate2, ite_eq_right h]

private theorem lookup_none_of_notMem_domain {α β : Type}
    (map : HolFiniteMapExact α β) {key : α} (h : key ∉ map.domain) :
    map.lookup key = none := by
  by_contra hne
  exact h hne

private theorem notMem_domain_of_lookup_none {α β : Type}
    (map : HolFiniteMapExact α β) {key : α} (h : map.lookup key = none) :
    key ∉ map.domain := by
  intro hmem
  exact hmem h

/-- HOL `splitLookup_thm`: splitting a map at a key preserves the invariant,
reports the key's value, orders both halves around the key, and decomposes the
semantic map.  Length note: HOL is 84 lines (3612-3695); Lean is 193 lines for
splitLookupThm plus 115 shared helper lines (308 total, about 3.7x, disclosed
over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "splitLookup_thm"
  (fmap_as_finite_support_result_observations := [Flapjack.Misc.BalancedMap.toFmap])]
theorem splitLookupThm {κ ν : Type} (tree left : Map κ ν) (value : Option ν)
    (right : Map κ ν) (cmp : κ → κ → Ordering) (key : κ) :
    goodCmp cmp ∧ invariant cmp tree ∧
      (left, value, right) = splitLookup cmp key tree →
    invariant cmp left ∧ invariant cmp right ∧
      (toFmap cmp tree).lookup (keySet cmp key) = value ∧
      keyOrdered cmp key left .gt ∧ keyOrdered cmp key right .lt ∧
      toFmap cmp tree =
        match value with
        | none => (toFmap cmp left).union (toFmap cmp right)
        | some found =>
          ((toFmap cmp left).union (toFmap cmp right)).updateEq
            (keySet cmp key, found) := by
  classical
  revert left value right
  induction tree with
  | tip =>
    intro left value right h
    obtain ⟨hgood, _hinv, hsplit⟩ := h
    simp only [splitLookup] at hsplit
    simp only [Prod.mk.injEq] at hsplit
    rcases hsplit with ⟨hleft, hvalue, hright⟩
    subst left
    subst value
    subst right
    refine ⟨by simp [invariant], by simp [invariant], ?_, by simp [keyOrdered],
      by simp [keyOrdered], ?_⟩
    · simp [toFmap, HolFiniteMapExact.lookup_empty]
    · simp [toFmap, HolFiniteMapExact.union_empty_right]
  | bin n root x l r ihL ihR =>
    intro left value right h
    obtain ⟨hgood, hinvT, hsplit⟩ := h
    rcases hinvT with ⟨hs, hrootL, hrootR, hb, hinvL, hinvR⟩
    cases hc : cmp key root with
    | lt =>
      rcases hsp : splitLookup cmp key l with ⟨lts, vs, gts⟩
      simp only [splitLookup, hc, hsp] at hsplit
      simp only [Prod.mk.injEq] at hsplit
      rcases hsplit with ⟨hleft, hvalue, hright⟩
      subst left
      subst value
      subst right
      have hIH := ihL lts vs gts ⟨hgood, hinvL, hsp.symm⟩
      rcases hIH with ⟨hinvLts, hinvGts, hlookL, hordLts, hordGts, hmapL⟩
      have hkxLts : keyOrdered cmp root lts .gt :=
        keyOrdered_of_toFmap_subset cmp root l lts .gt hgood hrootL
          (fun q hq => lookup_ne_none_of_case_map_left (toFmap cmp lts)
            (toFmap cmp gts) (keySet cmp key) vs (toFmap cmp l) hmapL hq)
      have hkxGts : keyOrdered cmp root gts .gt :=
        keyOrdered_of_toFmap_subset cmp root l gts .gt hgood hrootL
          (fun q hq => lookup_ne_none_of_case_map_right (toFmap cmp lts)
            (toFmap cmp gts) (keySet cmp key) vs (toFmap cmp l) hmapL hq)
      have hlink := linkThm root x gts r cmp
        ⟨hgood, hinvGts, hinvR, hkxGts, hrootR⟩
      have hkOrdR : keyOrdered cmp key r .lt :=
        orderedLtTrans cmp hgood key root r hc hrootR
      have hkLinkLt : keyOrdered cmp key (link root x gts r) .lt :=
        keyOrdered_of_toFmap_update cmp key gts r (link root x gts r) root x .lt
          hgood hordGts hkOrdR hc hlink.2
      have hkNotRoot : keySet cmp key ≠ keySet cmp root := by
        intro hset
        have heq := (keySetEq cmp key root hgood).mp hset
        cases hc.symm.trans heq
      have hAbsLts : keySet cmp root ∉ (toFmap cmp lts).domain := by
        apply notMem_domain_of_lookup_none
        exact lookup_keySet_none_of_keyOrdered cmp hgood root lts .gt hkxLts (by simp)
      have hrNone : (toFmap cmp r).lookup (keySet cmp key) = none :=
        lookup_keySet_none_of_keyOrdered cmp hgood key r .lt hkOrdR (by simp)
      cases vs with
      | none =>
          have hmapL' : toFmap cmp l =
              (toFmap cmp lts).union (toFmap cmp gts) := by
            simpa using hmapL
          have hlookUnion : ((toFmap cmp lts).union (toFmap cmp gts)).lookup
              (keySet cmp key) = none := by
            rw [← hmapL']
            exact hlookL
          have hlookT : (toFmap cmp (.bin n root x l r)).lookup
              (keySet cmp key) = none := by
            rw [toFmap_bin_lookup, ite_eq_right hkNotRoot, hmapL',
              hlookUnion, hrNone]
          have hmapT : toFmap cmp (.bin n root x l r) =
              (toFmap cmp lts).union (toFmap cmp (link root x gts r)) := by
            simp only [toFmap, hmapL', hlink.2]
            rw [union_assoc, update_union_of_absent _ _ _ _ hAbsLts]
          exact ⟨hinvLts, hlink.1, hlookT, hordLts, hkLinkLt, hmapT⟩
      | some found =>
          have hmapL' : toFmap cmp l =
              ((toFmap cmp lts).union (toFmap cmp gts)).updateEq
                (keySet cmp key, found) := by
            simpa using hmapL
          have hlookT : (toFmap cmp (.bin n root x l r)).lookup
              (keySet cmp key) = some found := by
            rw [toFmap_bin_lookup, ite_eq_right hkNotRoot, hmapL']
            simp [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
          have hmapT : toFmap cmp (.bin n root x l r) =
              ((toFmap cmp lts).union
                (toFmap cmp (link root x gts r))).updateEq
                  (keySet cmp key, found) := by
            simp only [toFmap, hmapL', hlink.2]
            rw [HolFiniteMapExact.union_updateEq_left]
            rw [updateEq_comm _ (keySet cmp key) found (keySet cmp root) x hkNotRoot]
            rw [union_assoc, update_union_of_absent _ _ _ _ hAbsLts]
          exact ⟨hinvLts, hlink.1, hlookT, hordLts, hkLinkLt, hmapT⟩
    | eq =>
      simp only [splitLookup, hc] at hsplit
      simp only [Prod.mk.injEq] at hsplit
      rcases hsplit with ⟨hleft, hvalue, hright⟩
      subst left
      subst value
      subst right
      have hset : keySet cmp key = keySet cmp root := (keySetEq cmp key root hgood).mpr hc
      refine ⟨hinvL, hinvR, ?_, ?_, ?_, ?_⟩
      · rw [toFmap_bin_lookup]
        simp [hset]
      · rw [keyOrdered_cmp_eq cmp hgood hc l .gt]
        exact hrootL
      · rw [keyOrdered_cmp_eq cmp hgood hc r .lt]
        exact hrootR
      · simp [toFmap, hset]
    | gt =>
      rcases hsp : splitLookup cmp key r with ⟨rlt, rv, rgt⟩
      simp only [splitLookup, hc, hsp] at hsplit
      simp only [Prod.mk.injEq] at hsplit
      rcases hsplit with ⟨hleft, hvalue, hright⟩
      subst left
      subst value
      subst right
      have hIH := ihR rlt rv rgt ⟨hgood, hinvR, hsp.symm⟩
      rcases hIH with ⟨hinvRlt, hinvRgt, hlookR, hordRlt, hordRgt, hmapR⟩
      have hkxRlt : keyOrdered cmp root rlt .lt :=
        keyOrdered_of_toFmap_subset cmp root r rlt .lt hgood hrootR
          (fun q hq => lookup_ne_none_of_case_map_left (toFmap cmp rlt)
            (toFmap cmp rgt) (keySet cmp key) rv (toFmap cmp r) hmapR hq)
      have hlink := linkThm root x l rlt cmp
        ⟨hgood, hinvL, hinvRlt, hrootL, hkxRlt⟩
      have hkOrdL : keyOrdered cmp key l .gt :=
        orderedGtTrans cmp hgood key root l hc hrootL
      have hkLinkGt : keyOrdered cmp key (link root x l rlt) .gt :=
        keyOrdered_of_toFmap_update cmp key l rlt (link root x l rlt) root x .gt
          hgood hkOrdL hordRlt hc hlink.2
      have hkNotRoot : keySet cmp key ≠ keySet cmp root := by
        intro hset
        have heq := (keySetEq cmp key root hgood).mp hset
        cases hc.symm.trans heq
      have hAbsL : keySet cmp key ∉ (toFmap cmp l).domain := by
        apply notMem_domain_of_lookup_none
        exact lookup_keySet_none_of_keyOrdered cmp hgood key l .gt hkOrdL (by simp)
      have hlNone : (toFmap cmp l).lookup (keySet cmp key) = none :=
        lookup_none_of_notMem_domain (toFmap cmp l) hAbsL
      cases rv with
      | none =>
          have hmapR' : toFmap cmp r =
              (toFmap cmp rlt).union (toFmap cmp rgt) := by
            simpa using hmapR
          have hlookUnion : ((toFmap cmp rlt).union (toFmap cmp rgt)).lookup
              (keySet cmp key) = none := by
            rw [← hmapR']
            exact hlookR
          have hlookT : (toFmap cmp (.bin n root x l r)).lookup
              (keySet cmp key) = none := by
            rw [toFmap_bin_lookup, ite_eq_right hkNotRoot, hmapR', hlNone]
            exact hlookUnion
          have hmapT : toFmap cmp (.bin n root x l r) =
              (toFmap cmp (link root x l rlt)).union (toFmap cmp rgt) := by
            simp only [toFmap, hmapR', hlink.2]
            rw [← union_assoc, HolFiniteMapExact.union_updateEq_left]
          exact ⟨hlink.1, hinvRgt, hlookT, hkLinkGt, hordRgt, hmapT⟩
      | some found =>
          have hmapR' : toFmap cmp r =
              ((toFmap cmp rlt).union (toFmap cmp rgt)).updateEq
                (keySet cmp key, found) := by
            simpa using hmapR
          have hlookT : (toFmap cmp (.bin n root x l r)).lookup
              (keySet cmp key) = some found := by
            rw [toFmap_bin_lookup, ite_eq_right hkNotRoot, hmapR']
            simp [hlNone, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
          have hmapT : toFmap cmp (.bin n root x l r) =
              ((toFmap cmp (link root x l rlt)).union
                (toFmap cmp rgt)).updateEq (keySet cmp key, found) := by
            simp only [toFmap, hmapR', hlink.2]
            rw [← update_union_of_absent (toFmap cmp l)
              ((toFmap cmp rlt).union (toFmap cmp rgt))
              (keySet cmp key) found hAbsL]
            rw [← union_assoc]
            rw [updateEq_comm _ (keySet cmp key) found (keySet cmp root) x hkNotRoot]
            rw [← HolFiniteMapExact.union_updateEq_left]
          exact ⟨hlink.1, hinvRgt, hlookT, hkLinkGt, hordRgt, hmapT⟩

private theorem lookup_split_left {κ ν : Type} (cmp : κ → κ → Ordering)
    (key q : κ) (tree left right : Map κ ν) (value : Option ν)
    (h : goodCmp cmp ∧ invariant cmp tree ∧
      (left, value, right) = splitLookup cmp key tree)
    (hq : cmp q key = .lt) :
    lookup cmp q tree = lookup cmp q left := by
  classical
  obtain ⟨hgood, hinv, hsplit⟩ := h
  rcases splitLookupThm tree left value right cmp key
      ⟨hgood, hinv, hsplit⟩ with
    ⟨hinvLeft, _hinvRight, _hlook, _hordLeft, hordRight, hmap⟩
  have hqk : cmp key q = .gt := (hgood.2.2.1 key q).mpr hq
  have hne : keySet cmp q ≠ keySet cmp key := by
    intro hset
    have heq := (keySetEq cmp q key hgood).mp hset
    cases hq.symm.trans heq
  have hrightNone : (toFmap cmp right).lookup (keySet cmp q) = none := by
    by_contra hdef
    have hclass := (keyOrderedToFmap cmp key right .lt hgood).mp hordRight
      (keySet cmp q) hdef
    have hcmp := (keySetCmpThm cmp key q .lt hgood).mp hclass
    cases hcmp.symm.trans hqk
  rw [lookupThm cmp q tree ⟨hgood, hinv⟩,
    lookupThm cmp q left ⟨hgood, hinvLeft⟩]
  cases value with
  | none =>
    have hmap' : toFmap cmp tree =
        (toFmap cmp left).union (toFmap cmp right) := by
      simpa using hmap
    rw [hmap', HolFiniteMapExact.lookup_union, hrightNone]
    cases hl : (toFmap cmp left).lookup (keySet cmp q) with
    | none => simp
    | some value => simp
  | some found =>
    have hmap' : toFmap cmp tree =
        ((toFmap cmp left).union (toFmap cmp right)).updateEq
          (keySet cmp key, found) := by
      simpa using hmap
    rw [hmap', HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
      ite_eq_right hne, HolFiniteMapExact.lookup_union, hrightNone]
    cases hl : (toFmap cmp left).lookup (keySet cmp q) with
    | none => simp
    | some value => simp

private theorem lookup_split_right {κ ν : Type} (cmp : κ → κ → Ordering)
    (key q : κ) (tree left right : Map κ ν) (value : Option ν)
    (h : goodCmp cmp ∧ invariant cmp tree ∧
      (left, value, right) = splitLookup cmp key tree)
    (hq : cmp q key = .gt) :
    lookup cmp q tree = lookup cmp q right := by
  classical
  obtain ⟨hgood, hinv, hsplit⟩ := h
  rcases splitLookupThm tree left value right cmp key
      ⟨hgood, hinv, hsplit⟩ with
    ⟨_hinvLeft, hinvRight, _hlook, hordLeft, _hordRight, hmap⟩
  have hqk : cmp key q = .lt := (hgood.2.2.1 q key).mp hq
  have hne : keySet cmp q ≠ keySet cmp key := by
    intro hset
    have heq := (keySetEq cmp q key hgood).mp hset
    cases hq.symm.trans heq
  have hleftNone : (toFmap cmp left).lookup (keySet cmp q) = none := by
    by_contra hdef
    have hclass := (keyOrderedToFmap cmp key left .gt hgood).mp hordLeft
      (keySet cmp q) hdef
    have hcmp := (keySetCmpThm cmp key q .gt hgood).mp hclass
    cases hcmp.symm.trans hqk
  rw [lookupThm cmp q tree ⟨hgood, hinv⟩,
    lookupThm cmp q right ⟨hgood, hinvRight⟩]
  cases value with
  | none =>
    have hmap' : toFmap cmp tree =
        (toFmap cmp left).union (toFmap cmp right) := by
      simpa using hmap
    rw [hmap', HolFiniteMapExact.lookup_union, hleftNone]
  | some found =>
    have hmap' : toFmap cmp tree =
        ((toFmap cmp left).union (toFmap cmp right)).updateEq
          (keySet cmp key, found) := by
      simpa using hmap
    rw [hmap', HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
      ite_eq_right hne, HolFiniteMapExact.lookup_union, hleftNone]

private theorem lookup_split_eq {κ ν : Type} (cmp : κ → κ → Ordering)
    (key q : κ) (tree left right : Map κ ν) (value : Option ν)
    (h : goodCmp cmp ∧ invariant cmp tree ∧
      (left, value, right) = splitLookup cmp key tree)
    (hq : cmp q key = .eq) :
    lookup cmp q tree = value := by
  classical
  obtain ⟨hgood, hinv, hsplit⟩ := h
  rcases splitLookupThm tree left value right cmp key
      ⟨hgood, hinv, hsplit⟩ with
    ⟨_hinvLeft, _hinvRight, hlook, _hordLeft, _hordRight, _hmap⟩
  have hset : keySet cmp q = keySet cmp key := (keySetEq cmp q key hgood).mpr hq
  rw [lookupThm cmp q tree ⟨hgood, hinv⟩, hset]
  exact hlook

private theorem cmp_lt_of_lookup_keyOrdered_gt {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (root : κ)
    (tree : Map κ ν) (hinv : invariant cmp tree)
    (hord : keyOrdered cmp root tree .gt) {q : κ} {v : ν}
    (hlook : lookup cmp q tree = some v) : cmp q root = .lt := by
  have hdef : (toFmap cmp tree).lookup (keySet cmp q) ≠ none := by
    rw [← lookupThm cmp q tree ⟨hgood, hinv⟩]
    simp [hlook]
  have hroot := cmp_of_keyOrdered_mem cmp hgood root q tree .gt hord hdef
  exact (hgood.2.2.1 root q).mp hroot

private theorem cmp_gt_of_lookup_keyOrdered_lt {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (root : κ)
    (tree : Map κ ν) (hinv : invariant cmp tree)
    (hord : keyOrdered cmp root tree .lt) {q : κ} {v : ν}
    (hlook : lookup cmp q tree = some v) : cmp q root = .gt := by
  have hdef : (toFmap cmp tree).lookup (keySet cmp q) ≠ none := by
    rw [← lookupThm cmp q tree ⟨hgood, hinv⟩]
    simp [hlook]
  have hroot := cmp_of_keyOrdered_mem cmp hgood root q tree .lt hord hdef
  exact (hgood.2.2.1 q root).mpr hroot

/-- HOL `submap'_thm`: the Boolean submap walk is true exactly when every
binding of the first tree has a matching binding in the second.  Length note:
HOL is 141 lines (3697-3837); Lean is 119 lines plus 118 split-lookup helper
lines (237 total, about 1.7x, under 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "submap'_thm"]
theorem submapThm {κ β γ : Type} (cmp : κ → κ → Ordering) (f : β → γ → Bool)
    (t1 : Map κ β) (t2 : Map κ γ) :
    goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2 →
    (submap' cmp f t1 t2 = true ↔
      ∀ (k : κ) (v : β), lookup cmp k t1 = some v →
        ∃ v' : γ, lookup cmp k t2 = some v' ∧ f v v' = true) := by
  classical
  revert t2
  induction t1 with
  | tip =>
    intro t2 h
    simp [submap', lookup]
  | bin n root x l r ihL ihR =>
    intro t2 h
    obtain ⟨hgood, hinvT1, hinvT2⟩ := h
    rcases hinvT1 with ⟨_hs, hrootL, hrootR, _hb, hinvL, hinvR⟩
    rcases hsp : splitLookup cmp root t2 with ⟨lt, value, gt⟩
    have hsplit := splitLookupThm t2 lt value gt cmp root
      ⟨hgood, hinvT2, hsp.symm⟩
    rcases hsplit with ⟨hinvLt, hinvGt, hlookT2, hordLt, hordGt, hmapT2⟩
    cases value with
    | none =>
      have hleft : submap' cmp f (.bin n root x l r) t2 = false := by
        cases t2 with
        | tip => rfl
        | bin n2 root2 x2 l2 r2 => simp [submap', hsp]
      have hlookRoot2 : lookup cmp root t2 = none := by
        rw [lookupThm cmp root t2 ⟨hgood, hinvT2⟩, hlookT2]
      have hlookRoot1 : lookup cmp root (.bin n root x l r) = some x := by
        simp [lookup, hgood.1 root]
      rw [hleft]
      constructor
      · intro hfalse
        simp at hfalse
      · intro hR
        obtain ⟨v', hv', _⟩ := hR root x hlookRoot1
        rw [hlookRoot2] at hv'
        contradiction
    | some y =>
      have hsubLeft := ihL lt ⟨hgood, hinvL, hinvLt⟩
      have hsubRight := ihR gt ⟨hgood, hinvR, hinvGt⟩
      have hleftIff : submap' cmp f (.bin n root x l r) t2 = true ↔
          (f x y = true ∧ submap' cmp f l lt = true ∧
            submap' cmp f r gt = true) := by
        cases t2 with
        | tip =>
          exfalso
          have hbad : splitLookup cmp root .tip = (lt, some y, gt) := hsp
          simp [splitLookup] at hbad
        | bin n2 root2 x2 l2 r2 =>
          simp [submap', hsp, Bool.and_eq_true, and_assoc]
      rw [hleftIff]
      constructor
      · rintro ⟨hfx, hsl, hsr⟩ k v hlook1
        cases hc : cmp k root with
        | lt =>
          have hlookL : lookup cmp k l = some v := by
            simpa [lookup, hc] using hlook1
          obtain ⟨v', hv', hf⟩ := (hsubLeft.mp hsl) k v hlookL
          refine ⟨v', ?_, hf⟩
          rw [lookup_split_left cmp root k t2 lt gt (some y)
            ⟨hgood, hinvT2, hsp.symm⟩ hc]
          exact hv'
        | eq =>
          have hlookEq : lookup cmp k t2 = some y :=
            lookup_split_eq cmp root k t2 lt gt (some y)
              ⟨hgood, hinvT2, hsp.symm⟩ hc
          have hvx : v = x := by
            have hsome : some x = some v := by
              simpa [lookup, hc] using hlook1
            exact (Option.some.inj hsome).symm
          refine ⟨y, hlookEq, ?_⟩
          rw [hvx]
          exact hfx
        | gt =>
          have hlookR : lookup cmp k r = some v := by
            simpa [lookup, hc] using hlook1
          obtain ⟨v', hv', hf⟩ := (hsubRight.mp hsr) k v hlookR
          refine ⟨v', ?_, hf⟩
          rw [lookup_split_right cmp root k t2 lt gt (some y)
            ⟨hgood, hinvT2, hsp.symm⟩ hc]
          exact hv'
      · intro hR
        have hroot1 : lookup cmp root (.bin n root x l r) = some x := by
          simp [lookup, hgood.1 root]
        obtain ⟨v', hv'2, hfx⟩ := hR root x hroot1
        have hroot2 : lookup cmp root t2 = some y :=
          lookup_split_eq cmp root root t2 lt gt (some y)
            ⟨hgood, hinvT2, hsp.symm⟩ (hgood.1 root)
        have hv'y : v' = y := by
          rw [hroot2] at hv'2
          exact (Option.some.inj hv'2).symm
        subst v'
        refine ⟨hfx, ?_, ?_⟩
        · apply hsubLeft.mpr
          intro k v hlookL
          have hc : cmp k root = .lt :=
            cmp_lt_of_lookup_keyOrdered_gt cmp hgood root l hinvL hrootL hlookL
          have hlook1 : lookup cmp k (.bin n root x l r) = some v := by
            simp [lookup, hc, hlookL]
          obtain ⟨w, hw2, hf⟩ := hR k v hlook1
          refine ⟨w, ?_, hf⟩
          rw [← lookup_split_left cmp root k t2 lt gt (some y)
            ⟨hgood, hinvT2, hsp.symm⟩ hc]
          exact hw2
        · apply hsubRight.mpr
          intro k v hlookR
          have hc : cmp k root = .gt :=
            cmp_gt_of_lookup_keyOrdered_lt cmp hgood root r hinvR hrootR hlookR
          have hlook1 : lookup cmp k (.bin n root x l r) = some v := by
            simp [lookup, hc, hlookR]
          obtain ⟨w, hw2, hf⟩ := hR k v hlook1
          refine ⟨w, ?_, hf⟩
          rw [← lookup_split_right cmp root k t2 lt gt (some y)
            ⟨hgood, hinvT2, hsp.symm⟩ hc]
          exact hw2

/-- HOL `isSubmapOfBy_thm`: the size shortcut combined with `submap'_thm`.
    When the first tree is larger, a key of the first tree's domain missing
    from the second gives the counterexample.  Length note: HOL is 27 lines
    (3839-3865); Lean is 56 lines (about 2.1x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "isSubmapOfBy_thm"]
theorem isSubmapOfByThm {κ ν1 ν2 : Type} (cmp : κ → κ → Ordering)
    (f : ν1 → ν2 → Bool) (t1 : Map κ ν1) (t2 : Map κ ν2) :
    goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2 →
    (isSubmapOfBy cmp f t1 t2 = true ↔
      ∀ (k : κ) (v : ν1), lookup cmp k t1 = some v →
        ∃ v' : ν2, lookup cmp k t2 = some v' ∧ f v v' = true) := by
  classical
  intro h
  obtain ⟨hgood, hinv1, hinv2⟩ := h
  have hsub := submapThm cmp f t1 t2 ⟨hgood, hinv1, hinv2⟩
  unfold isSubmapOfBy
  by_cases hsz : size t1 ≤ size t2
  · have hdec : decide (size t1 ≤ size t2) = true := decide_eq_true hsz
    rw [hdec, Bool.true_and]
    exact hsub
  · have hcardlt : (toFmap cmp t2).card < (toFmap cmp t1).card := by
      have h1 := sizeThm cmp t1 ⟨hgood, hinv1⟩
      have h2 := sizeThm cmp t2 ⟨hgood, hinv2⟩
      omega
    have hdec : decide (size t1 ≤ size t2) = false := decide_eq_false hsz
    simp only [hdec, Bool.false_and, Bool.false_eq_true, false_iff]
    intro hR
    have hnotsub : ¬ (toFmap cmp t1).domain ⊆ (toFmap cmp t2).domain := by
      intro hsubDom
      have hle := Set.ncard_le_ncard hsubDom
        (HolFiniteMapExact.domain_finite (toFmap cmp t2))
      have hc1 : (toFmap cmp t1).card =
          (toFmap cmp t1).domain.ncard := by
        rw [HolFiniteMapExact.card,
          ← Set.ncard_eq_toFinset_card _
            (HolFiniteMapExact.domain_finite (toFmap cmp t1))]
      have hc2 : (toFmap cmp t2).card =
          (toFmap cmp t2).domain.ncard := by
        rw [HolFiniteMapExact.card,
          ← Set.ncard_eq_toFinset_card _
            (HolFiniteMapExact.domain_finite (toFmap cmp t2))]
      omega
    rcases Set.not_subset.mp hnotsub with ⟨ks, hks1, hks2⟩
    have hks2none : (toFmap cmp t2).lookup ks = none := by
      by_contra hne
      exact hks2 hne
    cases hl1 : (toFmap cmp t1).lookup ks with
    | none => exact absurd hl1 hks1
    | some v =>
      obtain ⟨rep, hrep⟩ := toFmapKeySet cmp ks t1 (by simp [hl1])
      have hlook1 : lookup cmp rep t1 = some v := by
        rw [lookupThm cmp rep t1 ⟨hgood, hinv1⟩, ← hrep, hl1]
      have hlook2 : lookup cmp rep t2 = none := by
        rw [lookupThm cmp rep t2 ⟨hgood, hinv2⟩, ← hrep, hks2none]
      obtain ⟨v', hv', _⟩ := hR rep v hlook1
      rw [hlook2] at hv'
      contradiction

/-- HOL `isSubmapOf_thm`: specialize `isSubmapOfBy_thm` to total value
    equality, rendered by `decide (x = y)` under the usual `[DecidableEq]`
    binder for HOL's total equality.  Length note: HOL is 10 lines
    (3867-3876); Lean is 20 lines (2.0x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "isSubmapOf_thm"]
theorem isSubmapOfThm {κ ν : Type} [DecidableEq ν] (cmp : κ → κ → Ordering)
    (t1 t2 : Map κ ν) :
    goodCmp cmp ∧ invariant cmp t1 ∧ invariant cmp t2 →
    (isSubmapOf cmp t1 t2 = true ↔
      ∀ (k : κ) (v : ν), lookup cmp k t1 = some v →
        lookup cmp k t2 = some v) := by
  intro h
  have hby := isSubmapOfByThm cmp (fun x y : ν => decide (x = y)) t1 t2 h
  unfold isSubmapOf
  rw [hby]
  constructor
  · intro hall k v hv
    obtain ⟨v', hv2, hdec⟩ := hall k v hv
    have heq : v = v' := by simpa using hdec
    subst v'
    exact hv2
  · intro hall k v hv
    exact ⟨v, hall k v hv, decide_eq_true rfl⟩

end Flapjack.Misc.BalancedMap
