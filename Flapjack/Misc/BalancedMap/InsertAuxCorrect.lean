module

public import Flapjack.Misc.BalancedMap.InsertCorrect
public import Flapjack.Misc.BalancedMap.LookupSemantics
public import Flapjack.Misc.BalancedMap.Union
public import Flapjack.Misc.BalancedMap.DeleteCorrect.Infrastructure
public import Flapjack.Misc.BalancedMap.CardinalityCorrect
public import Flapjack.Misc.BalancedMap.KeySets
public import Flapjack.FiniteMap.AlistExact.Union
public import Flapjack.FiniteMap.FunionFupdateExact

@[expose] public section

/-!
# Balanced-map `lookup_insert`, `insertR_thm`, `insertMax_thm`, `insertMin_thm`

Ports those four theorems from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:1579-1701`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

private theorem updateEq_comm {α β : Type} [DecidableEq α]
    (map : HolFiniteMapExact α β) (key1 : α) (value1 : β)
    (key2 : α) (value2 : β) (h : key1 ≠ key2) :
    (map.updateEq (key1, value1)).updateEq (key2, value2) =
      (map.updateEq (key2, value2)).updateEq (key1, value1) := by
  apply HolFiniteMapExact.ext_lookup
  intro query
  have hcomm := congrFun (FUPDATE_HOL_comm map.lookup key1 value1 key2 value2 h)
    query
  simpa [HolFiniteMapExact.lookup_updateEq, HolFiniteMapExact.updateEq]
    using hcomm

private theorem size_eq_or_succ_of_update {κ ν : Type}
    (cmp : κ → κ → Ordering) (key : κ) (value : ν)
    (oldTree newTree : Map κ ν) (hgood : goodCmp cmp)
    (hinvOld : invariant cmp oldTree) (hinvNew : invariant cmp newTree)
    (hmap : toFmap cmp newTree =
      (toFmap cmp oldTree).updateEq (keySet cmp key, value)) :
    size newTree = size oldTree ∨ size newTree = size oldTree + 1 := by
  classical
  rw [sizeThm cmp newTree ⟨hgood, hinvNew⟩,
    sizeThm cmp oldTree ⟨hgood, hinvOld⟩, hmap,
    HolFiniteMapExact.card_updateEq]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr (by omega)

private theorem toFmap_bin_lookup_eq_left_of_defined {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (s : Nat)
    (root : κ) (value : ν) (left right : Map κ ν)
    (hinv : invariant cmp (.bin s root value left right)) (query : Set κ)
    (hdef : (toFmap cmp left).lookup query ≠ none) :
    (toFmap cmp (.bin s root value left right)).lookup query =
      (toFmap cmp left).lookup query := by
  have hlo := hinv.2.1
  have hrootNe : query ≠ keySet cmp root := by
    intro heq
    subst heq
    have hnone := lookup_keySet_none_of_keyOrdered cmp hgood root left .gt hlo
      (by simp)
    exact hdef hnone
  rw [toFmap_bin_lookup cmp s root value left right query, ite_eq_right hrootNe]
  cases hl : (toFmap cmp left).lookup query with
  | some found => rfl
  | none => exact absurd hl hdef

private theorem toFmap_bin_lookup_eq_right_of_defined {κ ν : Type}
    (cmp : κ → κ → Ordering) (hgood : goodCmp cmp) (s : Nat)
    (root : κ) (value : ν) (left right : Map κ ν)
    (hinv : invariant cmp (.bin s root value left right)) (query : Set κ)
    (hdef : (toFmap cmp right).lookup query ≠ none) :
    (toFmap cmp (.bin s root value left right)).lookup query =
      (toFmap cmp right).lookup query := by
  have hro := hinv.2.2.1
  have hrootNe : query ≠ keySet cmp root := by
    intro heq
    subst heq
    have hnone := lookup_keySet_none_of_keyOrdered cmp hgood root right .lt hro
      (by simp)
    exact hdef hnone
  have hdisj := (invProps cmp s root value left right ⟨hgood, hinv⟩).1
  have hleftNone : (toFmap cmp left).lookup query = none := by
    by_contra hne
    have hmemLeft :
        query ∈ {keys | (toFmap cmp left).lookup keys ≠ none} := by
      simp [hne]
    have hmemRight :
        query ∈ {keys | (toFmap cmp right).lookup keys ≠ none} := by
      simp [hdef]
    exact (Set.disjoint_left.mp hdisj hmemLeft) hmemRight
  rw [toFmap_bin_lookup cmp s root value left right query,
    ite_eq_right hrootNe, hleftNone]

/-- HOL `lookup_insert`.
Length note: HOL is 6 lines (1579-1584), Lean is 20 lines (about 3.3x,
disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "lookup_insert"]
theorem lookupInsert {κ ν : Type} (cmp : κ → κ → Ordering)
    (tree : Map κ ν) (key key' : κ) (value : ν)
    (premise : goodCmp cmp ∧ invariant cmp tree) :
    lookup cmp key (insert cmp key' value tree) =
      if cmp key key' = .eq then some value else lookup cmp key tree := by
  classical
  obtain ⟨hgood, hinv⟩ := premise
  have hinsert := insertThm cmp key' value tree ⟨hgood, hinv⟩
  have hkeys := keySetEq cmp key key' hgood
  rw [lookupThm cmp key (insert cmp key' value tree) ⟨hgood, hinsert.1⟩,
    hinsert.2, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
  by_cases heq : cmp key key' = .eq
  · have hset : keySet cmp key = keySet cmp key' := hkeys.mpr heq
    rw [ite_eq_left hset, ite_eq_left heq]
  · have hset : keySet cmp key ≠ keySet cmp key' := by
      intro hs
      exact heq (hkeys.mp hs)
    rw [ite_eq_right hset, ite_eq_right heq]
    exact (lookupThm cmp key tree ⟨hgood, hinv⟩).symm

open Classical in
private theorem insertR_aux {κ ν : Type} (cmp : κ → κ → Ordering)
    (tree : Map κ ν) :
    ∀ (key : κ) (value : ν), goodCmp cmp → invariant cmp tree →
      invariant cmp (insertR cmp key value tree) ∧
      toFmap cmp (insertR cmp key value tree) =
        if (toFmap cmp tree).lookup (keySet cmp key) ≠ none then
          toFmap cmp tree
        else (toFmap cmp tree).updateEq (keySet cmp key, value) := by
  induction tree with
  | tip =>
      intro key value hgood hinv
      have hnot : (toFmap cmp (.tip : Map κ ν)).lookup (keySet cmp key) = none := by
        simp [toFmap]
      refine ⟨?_, ?_⟩
      · simp [insertR, singleton, invariant, structureSize, keyOrdered, balanced, size]
      · rw [ite_eq_right (by simp [hnot])]
        apply HolFiniteMapExact.ext_lookup
        intro query
        simp [insertR, singleton, toFmap, HolFiniteMapExact.lookup_union,
          HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
  | bin s root oldValue left right ihleft ihright =>
      intro key value hgood hinv
      rcases hinv with ⟨hs, hlo, hro, hb, hil, hir⟩
      have hbinMap : toFmap cmp (.bin s root oldValue left right) =
          ((toFmap cmp left).union (toFmap cmp right)).updateEq
            (keySet cmp root, oldValue) := by
        simp [toFmap]
      cases hcmp : cmp key root with
      | eq =>
          have hk : keySet cmp key = keySet cmp root :=
            (keySetEq cmp key root hgood).mpr hcmp
          have hpresent :
              (toFmap cmp (.bin s root oldValue left right)).lookup
                (keySet cmp key) ≠ none := by
            rw [hbinMap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, hk]
            simp
          have hstep : insertR cmp key value (.bin s root oldValue left right) =
              .bin s root oldValue left right := by
            simp [insertR, hcmp]
          rw [hstep, ite_eq_left hpresent]
          exact ⟨⟨hs, hlo, hro, hb, hil, hir⟩, rfl⟩
      | lt =>
          let left' := insertR cmp key value left
          have ihL := ihleft key value hgood hil
          have hrootKey : cmp root key = .gt := (hgood.2.2.1 root key).mpr hcmp
          have hkeyNeRoot : keySet cmp key ≠ keySet cmp root := by
            intro hs
            have heq := (keySetEq cmp key root hgood).mp hs
            cases heq.symm.trans hcmp
          have hnewOrder : keyOrdered cmp root left' .gt := by
            apply (keyOrderedToFmap cmp root left' .gt hgood).mpr
            intro q hq
            have hq' := hq
            rw [show toFmap cmp left' =
                if (toFmap cmp left).lookup (keySet cmp key) ≠ none then
                  toFmap cmp left
                else (toFmap cmp left).updateEq (keySet cmp key, value)
              from ihL.2] at hq'
            by_cases hp : (toFmap cmp left).lookup (keySet cmp key) ≠ none
            · rw [ite_eq_left hp] at hq'
              exact (keyOrderedToFmap cmp root left .gt hgood).mp hlo q hq'
            · rw [ite_eq_right hp] at hq'
              simp only [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL] at hq'
              by_cases hqk : q = keySet cmp key
              · subst hqk
                exact (keySetCmpThm cmp root key .gt hgood).mpr hrootKey
              · rw [ite_eq_right hqk] at hq'
                exact (keyOrderedToFmap cmp root left .gt hgood).mp hlo q hq'
          have hsizeCases : size left' = size left ∨
              size left' = size left + 1 := by
            by_cases hp : (toFmap cmp left).lookup (keySet cmp key) ≠ none
            · left
              have hcard : (toFmap cmp left').card = (toFmap cmp left).card := by
                rw [ihL.2, ite_eq_left hp]
              rw [sizeThm cmp left' ⟨hgood, ihL.1⟩, hcard,
                ← sizeThm cmp left ⟨hgood, hil⟩]
            · have hmap : toFmap cmp left' =
                  (toFmap cmp left).updateEq (keySet cmp key, value) := by
                rw [ihL.2, ite_eq_right hp]
              exact size_eq_or_succ_of_update cmp key value left left' hgood hil
                ihL.1 hmap
          have halmost : almostBalancedL (size left') (size right) := by
            rcases hsizeCases with hsize | hsize
            · rw [hsize]
              exact (almostBalancedLThm _ _ hb).1
            · rw [hsize]
              exact (almostBalancedLThm _ _ hb).2.1
          have hbal := balanceLThm root oldValue left' right cmp
            ⟨hgood, hnewOrder, hro, halmost, ihL.1, hir⟩
          have hstep : insertR cmp key value (.bin s root oldValue left right) =
              balanceL root oldValue left' right := by
            simp [insertR, hcmp, left']
          rw [hstep]
          refine ⟨hbal.1, ?_⟩
          rw [hbal.2]
          have hrightNone : (toFmap cmp right).lookup (keySet cmp key) = none := by
            by_contra hdef
            have hlt := (keySetCmpThm cmp root key .lt hgood).mp
              ((keyOrderedToFmap cmp root right .lt hgood).mp hro
                (keySet cmp key) hdef)
            cases hrootKey.symm.trans hlt
          have htLookup :
              (toFmap cmp (.bin s root oldValue left right)).lookup
                (keySet cmp key) =
              (toFmap cmp left).lookup (keySet cmp key) := by
            rw [hbinMap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
              ite_eq_right hkeyNeRoot, HolFiniteMapExact.lookup_union]
            cases hl : (toFmap cmp left).lookup (keySet cmp key) with
            | some found => rfl
            | none => simp [hrightNone]
          by_cases hp : (toFmap cmp left).lookup (keySet cmp key) ≠ none
          · have htPresent :
                (toFmap cmp (.bin s root oldValue left right)).lookup
                  (keySet cmp key) ≠ none := by
              rw [htLookup]
              exact hp
            rw [ite_eq_left htPresent, ihL.2, ite_eq_left hp, hbinMap]
          · have hleftNone : (toFmap cmp left).lookup (keySet cmp key) = none := by
              cases h : (toFmap cmp left).lookup (keySet cmp key) with
              | none => rfl
              | some found =>
                  have hne : (toFmap cmp left).lookup (keySet cmp key) ≠ none := by
                    rw [h]
                    simp
                  exact absurd hne hp
            have htNotPresent :
                ¬ (toFmap cmp (.bin s root oldValue left right)).lookup
                  (keySet cmp key) ≠ none := by
              rw [htLookup, hleftNone]
              simp
            rw [ite_eq_right htNotPresent, ihL.2, ite_eq_right hp, hbinMap]
            rw [HolFiniteMapExact.union_updateEq_left]
            exact updateEq_comm _ (keySet cmp key) value (keySet cmp root)
              oldValue hkeyNeRoot
      | gt =>
          let right' := insertR cmp key value right
          have ihR := ihright key value hgood hir
          have hrootKey : cmp root key = .lt := (hgood.2.2.1 key root).mp hcmp
          have hkeyNeRoot : keySet cmp key ≠ keySet cmp root := by
            intro hs
            have heq := (keySetEq cmp key root hgood).mp hs
            cases heq.symm.trans hcmp
          have hnewOrder : keyOrdered cmp root right' .lt := by
            apply (keyOrderedToFmap cmp root right' .lt hgood).mpr
            intro q hq
            have hq' := hq
            rw [show toFmap cmp right' =
                if (toFmap cmp right).lookup (keySet cmp key) ≠ none then
                  toFmap cmp right
                else (toFmap cmp right).updateEq (keySet cmp key, value)
              from ihR.2] at hq'
            by_cases hp : (toFmap cmp right).lookup (keySet cmp key) ≠ none
            · rw [ite_eq_left hp] at hq'
              exact (keyOrderedToFmap cmp root right .lt hgood).mp hro q hq'
            · rw [ite_eq_right hp] at hq'
              simp only [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL] at hq'
              by_cases hqk : q = keySet cmp key
              · subst hqk
                exact (keySetCmpThm cmp root key .lt hgood).mpr hrootKey
              · rw [ite_eq_right hqk] at hq'
                exact (keyOrderedToFmap cmp root right .lt hgood).mp hro q hq'
          have hsizeCases : size right' = size right ∨
              size right' = size right + 1 := by
            by_cases hp : (toFmap cmp right).lookup (keySet cmp key) ≠ none
            · left
              have hcard : (toFmap cmp right').card = (toFmap cmp right).card := by
                rw [ihR.2, ite_eq_left hp]
              rw [sizeThm cmp right' ⟨hgood, ihR.1⟩, hcard,
                ← sizeThm cmp right ⟨hgood, hir⟩]
            · have hmap : toFmap cmp right' =
                  (toFmap cmp right).updateEq (keySet cmp key, value) := by
                rw [ihR.2, ite_eq_right hp]
              exact size_eq_or_succ_of_update cmp key value right right' hgood hir
                ihR.1 hmap
          have halmost : almostBalancedR (size left) (size right') := by
            rcases hsizeCases with hsize | hsize
            · rw [hsize]
              exact (almostBalancedRThm _ _ hb).1
            · rw [hsize]
              exact (almostBalancedRThm _ _ hb).2.1
          have hbal := balanceRThm root oldValue left right' cmp
            ⟨hgood, hnewOrder, hlo, halmost, hil, ihR.1⟩
          have hstep : insertR cmp key value (.bin s root oldValue left right) =
              balanceR root oldValue left right' := by
            simp [insertR, hcmp, right']
          rw [hstep]
          refine ⟨hbal.1, ?_⟩
          rw [hbal.2]
          have hleftNone : (toFmap cmp left).lookup (keySet cmp key) = none := by
            by_contra hdef
            have hgt := (keySetCmpThm cmp root key .gt hgood).mp
              ((keyOrderedToFmap cmp root left .gt hgood).mp hlo
                (keySet cmp key) hdef)
            cases hrootKey.symm.trans hgt
          have htLookup :
              (toFmap cmp (.bin s root oldValue left right)).lookup
                (keySet cmp key) =
              (toFmap cmp right).lookup (keySet cmp key) := by
            rw [hbinMap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
              ite_eq_right hkeyNeRoot, HolFiniteMapExact.lookup_union, hleftNone]
          by_cases hp : (toFmap cmp right).lookup (keySet cmp key) ≠ none
          · have htPresent :
                (toFmap cmp (.bin s root oldValue left right)).lookup
                  (keySet cmp key) ≠ none := by
              rw [htLookup]
              exact hp
            rw [ite_eq_left htPresent, ihR.2, ite_eq_left hp, hbinMap]
          · have hrightNone : (toFmap cmp right).lookup (keySet cmp key) = none := by
              cases h : (toFmap cmp right).lookup (keySet cmp key) with
              | none => rfl
              | some found =>
                  have hne : (toFmap cmp right).lookup (keySet cmp key) ≠ none := by
                    rw [h]
                    simp
                  exact absurd hne hp
            have htNotPresent :
                ¬ (toFmap cmp (.bin s root oldValue left right)).lookup
                  (keySet cmp key) ≠ none := by
              rw [htLookup, hrightNone]
              simp
            rw [ite_eq_right htNotPresent, ihR.2, ite_eq_right hp, hbinMap]
            have hleftAbsent : keySet cmp key ∉ (toFmap cmp left).domain := by
              intro hmem
              simp only [HolFiniteMapExact.domain, Set.mem_ofPred_eq] at hmem
              exact hmem hleftNone
            rw [HolFiniteMapExact.funionFupdate2, ite_eq_right hleftAbsent]
            exact updateEq_comm _ (keySet cmp key) value (keySet cmp root)
              oldValue hkeyNeRoot

/-- HOL `insertR_thm`: `insertR` preserves the invariant and leaves an
existing comparator class unchanged, otherwise inserts the binding.
Length note: HOL is 52 lines (1590-1641), Lean is 234 lines for insertR_aux
plus 97 lines of shared helpers/lookupInsert and a 13-line wrapper (344 lines
total, about 6.6x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "insertR_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])]
theorem insertRThm {κ ν : Type} (tree : Map κ ν)
    (cmp : κ → κ → Ordering) (key : κ) (value : ν)
    (premise : goodCmp cmp ∧ invariant cmp tree) :
    invariant cmp (insertR cmp key value tree) ∧
      toFmap cmp (insertR cmp key value tree) =
        if (toFmap cmp tree).lookup (keySet cmp key) ≠ none then
          toFmap cmp tree
        else (toFmap cmp tree).updateEq (keySet cmp key, value) := by
  open Classical in
  exact insertR_aux cmp tree key value premise.1 premise.2

private theorem insertMax_aux {κ ν : Type} (cmp : κ → κ → Ordering)
    (tree : Map κ ν) :
    ∀ (key : κ) (value : ν), goodCmp cmp → invariant cmp tree →
      (∀ k1 : Set κ, (toFmap cmp tree).lookup k1 ≠ none →
        keySetCmp cmp key k1 .gt) →
      invariant cmp (insertMax key value tree) ∧
      toFmap cmp (insertMax key value tree) =
        (toFmap cmp tree).updateEq (keySet cmp key, value) := by
  induction tree with
  | tip =>
      intro key value hgood hinv hkey
      constructor
      · simp [insertMax, singleton, invariant, structureSize, keyOrdered, balanced, size]
      · apply HolFiniteMapExact.ext_lookup
        intro query
        simp [insertMax, singleton, toFmap, HolFiniteMapExact.lookup_union,
          HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
  | bin s root oldValue left right ihleft ihright =>
      intro key value hgood hinv hkey
      rcases hinv with ⟨_hs, hlo, hro, hb, hil, hir⟩
      have hbinMap : toFmap cmp (.bin s root oldValue left right) =
          ((toFmap cmp left).union (toFmap cmp right)).updateEq
            (keySet cmp root, oldValue) := by
        simp [toFmap]
      have hrootDef :
          (toFmap cmp (.bin s root oldValue left right)).lookup
            (keySet cmp root) ≠ none := by
        rw [hbinMap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
        simp
      have hrootGt : cmp key root = .gt :=
        (keySetCmpThm cmp key root .gt hgood).mp
          (hkey (keySet cmp root) hrootDef)
      have hrootLt : cmp root key = .lt := (hgood.2.2.1 key root).mp hrootGt
      have hrightCond : ∀ k1 : Set κ,
          (toFmap cmp right).lookup k1 ≠ none →
            keySetCmp cmp key k1 .gt := by
        intro k1 hdef
        apply hkey k1
        rw [toFmap_bin_lookup_eq_right_of_defined cmp hgood s root oldValue
          left right ⟨_hs, hlo, hro, hb, hil, hir⟩ k1 hdef]
        exact hdef
      have ihR := ihright key value hgood hir hrightCond
      have hnewOrder : keyOrdered cmp root (insertMax key value right) .lt :=
        keyOrderedOfSemanticUpdate cmp root key value right
          (insertMax key value right) .lt hgood hro hrootLt ihR.2
      have hsizeCases : size (insertMax key value right) = size right ∨
          size (insertMax key value right) = size right + 1 :=
        size_eq_or_succ_of_update cmp key value right
          (insertMax key value right) hgood hir ihR.1 ihR.2
      have halmost : almostBalancedR (size left)
          (size (insertMax key value right)) := by
        rcases hsizeCases with hsize | hsize
        · rw [hsize]
          exact (almostBalancedRThm _ _ hb).1
        · rw [hsize]
          exact (almostBalancedRThm _ _ hb).2.1
      have hbal := balanceRThm root oldValue left
        (insertMax key value right) cmp
        ⟨hgood, hnewOrder, hlo, halmost, hil, ihR.1⟩
      have hstep : insertMax key value (.bin s root oldValue left right) =
          balanceR root oldValue left (insertMax key value right) := by
        simp [insertMax]
      rw [hstep]
      refine ⟨hbal.1, ?_⟩
      rw [hbal.2, ihR.2, hbinMap]
      have hleftNone : (toFmap cmp left).lookup (keySet cmp key) = none := by
        by_contra hdef
        have htreeDef :
            (toFmap cmp (.bin s root oldValue left right)).lookup
              (keySet cmp key) ≠ none := by
          rw [toFmap_bin_lookup_eq_left_of_defined cmp hgood s root oldValue
            left right ⟨_hs, hlo, hro, hb, hil, hir⟩ _ hdef]
          exact hdef
        have hc := hkey (keySet cmp key) htreeDef
        have heq : cmp key key = .gt := (keySetCmpThm cmp key key .gt hgood).mp hc
        cases heq.symm.trans (hgood.1 key)
      have hleftAbsent : keySet cmp key ∉ (toFmap cmp left).domain := by
        intro hmem
        simp only [HolFiniteMapExact.domain, Set.mem_ofPred_eq] at hmem
        exact hmem hleftNone
      have hkeyNeRoot : keySet cmp key ≠ keySet cmp root := by
        intro hs
        have heq := (keySetEq cmp key root hgood).mp hs
        cases hrootGt.symm.trans heq
      rw [HolFiniteMapExact.funionFupdate2, ite_eq_right hleftAbsent]
      exact updateEq_comm _ (keySet cmp key) value (keySet cmp root)
        oldValue hkeyNeRoot

/-- HOL `insertMax_thm`: inserting a binding above every existing key
preserves the invariant and updates the semantic map.
Length note: HOL is 27 lines (1643-1669), Lean is 93 lines for insertMax_aux
plus the 73-line shared helper block and 13-line wrapper (179 lines total,
about 6.6x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "insertMax_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])]
theorem insertMaxThm {κ ν : Type} (tree : Map κ ν)
    (cmp : κ → κ → Ordering) (key : κ) (value : ν)
    (premise : goodCmp cmp ∧ invariant cmp tree ∧
      (∀ k1 : Set κ, (toFmap cmp tree).lookup k1 ≠ none →
        keySetCmp cmp key k1 .gt)) :
    invariant cmp (insertMax key value tree) ∧
      toFmap cmp (insertMax key value tree) =
        (toFmap cmp tree).updateEq (keySet cmp key, value) := by
  exact insertMax_aux cmp tree key value premise.1 premise.2.1 premise.2.2

private theorem insertMin_aux {κ ν : Type} (cmp : κ → κ → Ordering)
    (tree : Map κ ν) :
    ∀ (key : κ) (value : ν), goodCmp cmp → invariant cmp tree →
      (∀ k1 : Set κ, (toFmap cmp tree).lookup k1 ≠ none →
        keySetCmp cmp key k1 .lt) →
      invariant cmp (insertMin key value tree) ∧
      toFmap cmp (insertMin key value tree) =
        (toFmap cmp tree).updateEq (keySet cmp key, value) := by
  induction tree with
  | tip =>
      intro key value hgood hinv hkey
      constructor
      · simp [insertMin, singleton, invariant, structureSize, keyOrdered, balanced, size]
      · apply HolFiniteMapExact.ext_lookup
        intro query
        simp [insertMin, singleton, toFmap, HolFiniteMapExact.lookup_union,
          HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
  | bin s root oldValue left right ihleft ihright =>
      intro key value hgood hinv hkey
      rcases hinv with ⟨_hs, hlo, hro, hb, hil, hir⟩
      have hbinMap : toFmap cmp (.bin s root oldValue left right) =
          ((toFmap cmp left).union (toFmap cmp right)).updateEq
            (keySet cmp root, oldValue) := by
        simp [toFmap]
      have hrootDef :
          (toFmap cmp (.bin s root oldValue left right)).lookup
            (keySet cmp root) ≠ none := by
        rw [hbinMap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]
        simp
      have hrootLt : cmp key root = .lt :=
        (keySetCmpThm cmp key root .lt hgood).mp
          (hkey (keySet cmp root) hrootDef)
      have hrootGt : cmp root key = .gt := (hgood.2.2.1 root key).mpr hrootLt
      have hleftCond : ∀ k1 : Set κ,
          (toFmap cmp left).lookup k1 ≠ none →
            keySetCmp cmp key k1 .lt := by
        intro k1 hdef
        apply hkey k1
        rw [toFmap_bin_lookup_eq_left_of_defined cmp hgood s root oldValue
          left right ⟨_hs, hlo, hro, hb, hil, hir⟩ k1 hdef]
        exact hdef
      have ihL := ihleft key value hgood hil hleftCond
      have hnewOrder : keyOrdered cmp root (insertMin key value left) .gt :=
        keyOrderedOfSemanticUpdate cmp root key value left
          (insertMin key value left) .gt hgood hlo hrootGt ihL.2
      have hsizeCases : size (insertMin key value left) = size left ∨
          size (insertMin key value left) = size left + 1 :=
        size_eq_or_succ_of_update cmp key value left
          (insertMin key value left) hgood hil ihL.1 ihL.2
      have halmost : almostBalancedL (size (insertMin key value left))
          (size right) := by
        rcases hsizeCases with hsize | hsize
        · rw [hsize]
          exact (almostBalancedLThm _ _ hb).1
        · rw [hsize]
          exact (almostBalancedLThm _ _ hb).2.1
      have hbal := balanceLThm root oldValue
        (insertMin key value left) right cmp
        ⟨hgood, hnewOrder, hro, halmost, ihL.1, hir⟩
      have hstep : insertMin key value (.bin s root oldValue left right) =
          balanceL root oldValue (insertMin key value left) right := by
        simp [insertMin]
      rw [hstep]
      refine ⟨hbal.1, ?_⟩
      rw [hbal.2, ihL.2, hbinMap]
      have hkeyNeRoot : keySet cmp key ≠ keySet cmp root := by
        intro hs
        have heq := (keySetEq cmp key root hgood).mp hs
        cases hrootLt.symm.trans heq
      rw [HolFiniteMapExact.union_updateEq_left]
      exact updateEq_comm _ (keySet cmp key) value (keySet cmp root)
        oldValue hkeyNeRoot

/-- HOL `insertMin_thm`: inserting a binding below every existing key
preserves the invariant and updates the semantic map.
Length note: HOL is 31 lines (1671-1701), Lean is 78 lines for insertMin_aux
plus the 73-line shared helper block and 13-line wrapper (164 lines total,
about 5.3x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "insertMin_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])]
theorem insertMinThm {κ ν : Type} (tree : Map κ ν)
    (cmp : κ → κ → Ordering) (key : κ) (value : ν)
    (premise : goodCmp cmp ∧ invariant cmp tree ∧
      (∀ k1 : Set κ, (toFmap cmp tree).lookup k1 ≠ none →
        keySetCmp cmp key k1 .lt)) :
    invariant cmp (insertMin key value tree) ∧
      toFmap cmp (insertMin key value tree) =
        (toFmap cmp tree).updateEq (keySet cmp key, value) := by
  exact insertMin_aux cmp tree key value premise.1 premise.2.1 premise.2.2

end Flapjack.Misc.BalancedMap
