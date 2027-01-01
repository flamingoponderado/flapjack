module

public import Flapjack.Misc.BalancedMap.DeleteCorrect.Infrastructure

@[expose] public section

/-!
# Balanced-map `deleteFindMax` correctness

Port of HOL `Theorem deleteFindMax`
(`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:1834-1964`).
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

/-- Helper induction statement for `deleteFindMax`, with `cmp` fixed. -/
private theorem deleteFindMax_aux {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (cmp : κ → κ → Ordering) (tree : Map κ ν) :
    ∀ (tree' : Map κ ν) (key : κ) (value : ν),
      (goodCmp cmp ∧ invariant cmp tree ∧ null tree = false ∧
        deleteFindMax tree = ((key, value), tree')) →
      invariant cmp tree' ∧ keyOrdered cmp key tree' .gt ∧
        (toFmap cmp tree).lookup (keySet cmp key) = some value ∧
        toFmap cmp tree' = HolFiniteMapExact.drestrict (toFmap cmp tree)
          ((toFmap cmp tree).domain \ {keySet cmp key}) := by
  induction tree with
  | tip =>
      intro tree' key value premise
      obtain ⟨_, _, hnull, _⟩ := premise
      simp [null] at hnull
  | bin s root rootValue left right _ihleft ihright =>
      intro tree' key value premise
      obtain ⟨hgood, hinv, _hnull, hdel⟩ := premise
      rcases hinv with ⟨_hs, hlo, hro, hb, hil, hir⟩
      cases right with
      | tip =>
          simp only [deleteFindMax] at hdel
          simp only [Prod.mk.injEq] at hdel
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdel
          refine ⟨hil, hlo, ?_, ?_⟩
          · simp only [toFmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
              ite_true]
          · apply HolFiniteMapExact.ext_lookup
            intro query
            rw [drestrict_domain_erase_lookup]
            by_cases hq : query = keySet cmp root
            · subst hq
              have hnoneLeft : (toFmap cmp left).lookup (keySet cmp root) = none := by
                apply lookup_keySet_none_of_keyOrdered cmp hgood root left .gt hlo
                intro hgtEq
                cases hgtEq
              rw [ite_eq_left rfl, hnoneLeft]
            · rw [ite_eq_right hq]
              simp only [toFmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                HolFiniteMapExact.lookup_union, ite_eq_right hq]
              cases hleft : (toFmap cmp left).lookup query with
              | none => rfl
              | some found => rfl
      | bin rs rroot rvalue rleft rright =>
          cases hrec : deleteFindMax (.bin rs rroot rvalue rleft rright) with
          | mk inner r' =>
              cases inner with
              | mk km m =>
                  simp only [deleteFindMax, hrec] at hdel
                  simp only [Prod.mk.injEq] at hdel
                  obtain ⟨⟨hkm, hm⟩, htree'⟩ := hdel
                  have ih := ihright r' km m ⟨hgood, hir, by simp [null], hrec⟩
                  obtain ⟨hinvR', horderR', hlookupR, hmapR⟩ := ih
                  rw [← hkm, ← hm, ← htree']
                  have hrightDefined : (toFmap cmp (.bin rs rroot rvalue rleft rright)).lookup
                      (keySet cmp km) ≠ none := by
                    rw [hlookupR]
                    simp
                  have hrootLess : cmp root km = .lt :=
                    cmp_of_keyOrdered_mem cmp hgood root km
                      (.bin rs rroot rvalue rleft rright) .lt hro hrightDefined
                  have hrootGt : cmp km root = .gt :=
                    (hgood.2.2.1 km root).mpr hrootLess
                  have hne : keySet cmp km ≠ keySet cmp root := by
                    intro hset
                    have heq := (keySetEq cmp km root hgood).mp hset
                    cases hrootGt.symm.trans heq
                  have hleftOrder : keyOrdered cmp km left .gt :=
                    orderedGtTrans cmp hgood km root left hrootGt hlo
                  have hnoneLeft : (toFmap cmp left).lookup (keySet cmp km) = none := by
                    apply lookup_keySet_none_of_keyOrdered cmp hgood km left .gt hleftOrder
                    intro hgtEq
                    cases hgtEq
                  have hsizeR' : size r' =
                      size (.bin rs rroot rvalue rleft rright) - 1 :=
                    size_drestrict_domain_erase_of_defined cmp
                      (.bin rs rroot rvalue rleft rright) r' (keySet cmp km)
                      hgood hir hinvR' hmapR hrightDefined
                  have halmost : almostBalancedL (size left) (size r') := by
                    rw [hsizeR']
                    exact (almostBalancedLThm (size left)
                      (size (.bin rs rroot rvalue rleft rright)) hb).2.2
                  have hroR' : keyOrdered cmp root r' .lt :=
                    keyOrdered_of_toFmap_drestrict cmp root
                      (.bin rs rroot rvalue rleft rright) r' .lt hgood hro
                      ((toFmap cmp (.bin rs rroot rvalue rleft rright)).domain \
                        {keySet cmp km}) hmapR
                  have hbal := balanceLThm root rootValue left r' cmp
                    ⟨hgood, hlo, hroR', halmost, hil, hinvR'⟩
                  have hmapOrder := keyOrdered_of_toFmap_update cmp km left r'
                    (balanceL root rootValue left r') root rootValue .gt hgood
                    hleftOrder horderR' hrootGt hbal.2
                  have hlookupT :
                      (toFmap cmp (.bin s root rootValue left
                        (.bin rs rroot rvalue rleft rright))).lookup
                        (keySet cmp km) = some m := by
                    classical
                    rw [toFmap_bin_lookup]
                    rw [ite_eq_right hne]
                    simp [hnoneLeft, hlookupR]
                  refine ⟨hbal.1, hmapOrder, hlookupT, ?_⟩
                  apply HolFiniteMapExact.ext_lookup
                  intro query
                  rw [hbal.2, drestrict_domain_erase_lookup]
                  have hr'None : (toFmap cmp r').lookup (keySet cmp km) = none := by
                    rw [hmapR, drestrict_domain_erase_lookup]
                    simp
                  have hr'Lookup (hq : query ≠ keySet cmp km) :
                      (toFmap cmp r').lookup query =
                        (toFmap cmp (.bin rs rroot rvalue rleft rright)).lookup query := by
                    rw [hmapR, drestrict_domain_erase_lookup, ite_eq_right hq]
                  by_cases hqkm : query = keySet cmp km
                  · subst hqkm
                    rw [ite_eq_left rfl]
                    rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                      ite_eq_right hne, HolFiniteMapExact.lookup_union,
                      hnoneLeft, hr'None]
                  · rw [ite_eq_right hqkm]
                    conv_rhs => rw [toFmap_bin_lookup cmp s root rootValue
                      left (.bin rs rroot rvalue rleft rright) query]
                    by_cases hqroot : query = keySet cmp root
                    · subst hqroot
                      rw [ite_eq_left rfl, HolFiniteMapExact.lookup_updateEq,
                        FUPDATE_HOL, ite_eq_left rfl]
                    · rw [ite_eq_right hqroot, HolFiniteMapExact.lookup_updateEq,
                        FUPDATE_HOL, ite_eq_right hqroot,
                        HolFiniteMapExact.lookup_union, hr'Lookup hqkm]
                      rfl

/-- HOL `deleteFindMax`: the maximum binding is removed, its invariant and
key order survive, its lookup returns the value, and the remaining semantic
map is the restricted original domain without the extracted key.
Length note: HOL is 129 lines (1834-1962); Lean is 136 lines plus 149 lines
of untagged delete-family helper declarations in
`DeleteCorrect/Infrastructure.lean` (285 lines total, about 2.2x, disclosed
over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "deleteFindMax"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap, Flapjack.HolFiniteMapExact.drestrict])
  (total_function_inhabitants := [κ, ν])]
theorem deleteFindMaxThm {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (tree tree' : Map κ ν) (key : κ) (value : ν) (cmp : κ → κ → Ordering)
    (premise : goodCmp cmp ∧ invariant cmp tree ∧ null tree = false ∧
      deleteFindMax tree = ((key, value), tree')) :
    invariant cmp tree' ∧ keyOrdered cmp key tree' .gt ∧
      (toFmap cmp tree).lookup (keySet cmp key) = some value ∧
      toFmap cmp tree' = HolFiniteMapExact.drestrict (toFmap cmp tree)
        ((toFmap cmp tree).domain \ {keySet cmp key}) :=
  deleteFindMax_aux cmp tree tree' key value premise

end Flapjack.Misc.BalancedMap
