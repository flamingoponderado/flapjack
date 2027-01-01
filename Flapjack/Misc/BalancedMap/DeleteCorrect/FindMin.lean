module

public import Flapjack.Misc.BalancedMap.DeleteCorrect.Infrastructure

@[expose] public section

/-!
# Balanced-map `deleteFindMin` correctness

Port of HOL `Theorem deleteFindMin`
(`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:1703-1834`).
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

/-- Helper induction statement for `deleteFindMin`, with `cmp` fixed. -/
private theorem deleteFindMin_aux {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (cmp : κ → κ → Ordering) (tree : Map κ ν) :
    ∀ (tree' : Map κ ν) (key : κ) (value : ν),
      (goodCmp cmp ∧ invariant cmp tree ∧ null tree = false ∧
        deleteFindMin tree = ((key, value), tree')) →
      invariant cmp tree' ∧ keyOrdered cmp key tree' .lt ∧
        (toFmap cmp tree).lookup (keySet cmp key) = some value ∧
        toFmap cmp tree' = HolFiniteMapExact.drestrict (toFmap cmp tree)
          ((toFmap cmp tree).domain \ {keySet cmp key}) := by
  induction tree with
  | tip =>
      intro tree' key value premise
      obtain ⟨_, _, hnull, _⟩ := premise
      simp [null] at hnull
  | bin s root rootValue left right ihleft _ihright =>
      intro tree' key value premise
      obtain ⟨hgood, hinv, _hnull, hdel⟩ := premise
      rcases hinv with ⟨_hs, hlo, hro, hb, hil, hir⟩
      cases left with
      | tip =>
          simp only [deleteFindMin] at hdel
          simp only [Prod.mk.injEq] at hdel
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdel
          refine ⟨hir, hro, ?_, ?_⟩
          · simp only [toFmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
              ite_true]
          · apply HolFiniteMapExact.ext_lookup
            intro query
            rw [drestrict_domain_erase_lookup]
            by_cases hq : query = keySet cmp root
            · subst hq
              have hnoneRight : (toFmap cmp right).lookup (keySet cmp root) = none := by
                apply lookup_keySet_none_of_keyOrdered cmp hgood root right .lt hro
                intro hltEq
                cases hltEq
              rw [ite_eq_left rfl, hnoneRight]
            · rw [ite_eq_right hq]
              simp only [toFmap, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                HolFiniteMapExact.lookup_union, ite_eq_right hq]
              simp
      | bin ls lroot lvalue lleft lright =>
          cases hrec : deleteFindMin (.bin ls lroot lvalue lleft lright) with
          | mk inner l' =>
              cases inner with
              | mk km m =>
                  simp only [deleteFindMin, hrec] at hdel
                  simp only [Prod.mk.injEq] at hdel
                  obtain ⟨⟨hkm, hm⟩, htree'⟩ := hdel
                  have ih := ihleft l' km m ⟨hgood, hil, by simp [null], hrec⟩
                  obtain ⟨hinvL', horderL', hlookupL, hmapL⟩ := ih
                  rw [← hkm, ← hm, ← htree']
                  have hleftDefined : (toFmap cmp (.bin ls lroot lvalue lleft lright)).lookup
                      (keySet cmp km) ≠ none := by
                    rw [hlookupL]
                    simp
                  have hkgt : cmp root km = .gt :=
                    cmp_of_keyOrdered_mem cmp hgood root km
                      (.bin ls lroot lvalue lleft lright) .gt hlo hleftDefined
                  have hrootLt : cmp km root = .lt := (hgood.2.2.1 root km).mp hkgt
                  have hne : keySet cmp km ≠ keySet cmp root := by
                    intro hset
                    have heq := (keySetEq cmp km root hgood).mp hset
                    cases hrootLt.symm.trans heq
                  have hrightOrder : keyOrdered cmp km right .lt :=
                    orderedLtTrans cmp hgood km root right hrootLt hro
                  have hnoneRight : (toFmap cmp right).lookup (keySet cmp km) = none := by
                    apply lookup_keySet_none_of_keyOrdered cmp hgood km right .lt hrightOrder
                    intro hltEq
                    cases hltEq
                  have hsizeL' : size l' =
                      size (.bin ls lroot lvalue lleft lright) - 1 :=
                    size_drestrict_domain_erase_of_defined cmp
                      (.bin ls lroot lvalue lleft lright) l' (keySet cmp km)
                      hgood hil hinvL' hmapL hleftDefined
                  have halmost : almostBalancedR (size l') (size right) := by
                    rw [hsizeL']
                    exact (almostBalancedRThm (size (.bin ls lroot lvalue lleft lright))
                      (size right) hb).2.2
                  have hloL' : keyOrdered cmp root l' .gt :=
                    keyOrdered_of_toFmap_drestrict cmp root
                      (.bin ls lroot lvalue lleft lright) l' .gt hgood hlo
                      ((toFmap cmp (.bin ls lroot lvalue lleft lright)).domain \
                        {keySet cmp km}) hmapL
                  have hbal := balanceRThm root rootValue l' right cmp
                    ⟨hgood, hro, hloL', halmost, hinvL', hir⟩
                  have hmapOrder := keyOrdered_of_toFmap_update cmp km l' right
                    (balanceR root rootValue l' right) root rootValue .lt hgood
                    horderL' hrightOrder hrootLt hbal.2
                  have hlookupT :
                      (toFmap cmp (.bin s root rootValue
                        (.bin ls lroot lvalue lleft lright) right)).lookup
                        (keySet cmp km) = some m := by
                    classical
                    rw [toFmap_bin_lookup]
                    rw [ite_eq_right hne]
                    simp [hlookupL]
                  refine ⟨hbal.1, hmapOrder, hlookupT, ?_⟩
                  apply HolFiniteMapExact.ext_lookup
                  intro query
                  rw [hbal.2, drestrict_domain_erase_lookup]
                  have hl'None : (toFmap cmp l').lookup (keySet cmp km) = none := by
                    rw [hmapL, drestrict_domain_erase_lookup]
                    simp
                  have hl'Lookup (hq : query ≠ keySet cmp km) :
                      (toFmap cmp l').lookup query =
                        (toFmap cmp (.bin ls lroot lvalue lleft lright)).lookup query := by
                    rw [hmapL, drestrict_domain_erase_lookup, ite_eq_right hq]
                  by_cases hqkm : query = keySet cmp km
                  · subst hqkm
                    rw [ite_eq_left rfl]
                    rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                      ite_eq_right hne, HolFiniteMapExact.lookup_union,
                      hl'None, hnoneRight]
                  · rw [ite_eq_right hqkm]
                    conv_rhs => rw [toFmap_bin_lookup cmp s root rootValue
                      (.bin ls lroot lvalue lleft lright) right query]
                    by_cases hqroot : query = keySet cmp root
                    · subst hqroot
                      rw [ite_eq_left rfl, HolFiniteMapExact.lookup_updateEq,
                        FUPDATE_HOL, ite_eq_left rfl]
                    · rw [ite_eq_right hqroot, HolFiniteMapExact.lookup_updateEq,
                        FUPDATE_HOL, ite_eq_right hqroot,
                        HolFiniteMapExact.lookup_union, hl'Lookup hqkm]
                      rfl

/-- HOL `deleteFindMin`: the minimum binding is removed, its invariant and
key order survive, its lookup returns the value, and the remaining semantic
map is the restricted original domain without the extracted key.
Length note: HOL is 130 lines (1703-1832); Lean is 133 lines plus 149 lines
of untagged delete-family helper declarations in
`DeleteCorrect/Infrastructure.lean` (282 lines total, about 2.2x, disclosed
over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "deleteFindMin"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap, Flapjack.HolFiniteMapExact.drestrict])
  (total_function_inhabitants := [κ, ν])]
theorem deleteFindMinThm {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (tree tree' : Map κ ν) (key : κ) (value : ν) (cmp : κ → κ → Ordering)
    (premise : goodCmp cmp ∧ invariant cmp tree ∧ null tree = false ∧
      deleteFindMin tree = ((key, value), tree')) :
    invariant cmp tree' ∧ keyOrdered cmp key tree' .lt ∧
      (toFmap cmp tree).lookup (keySet cmp key) = some value ∧
      toFmap cmp tree' = HolFiniteMapExact.drestrict (toFmap cmp tree)
        ((toFmap cmp tree).domain \ {keySet cmp key}) :=
  deleteFindMin_aux cmp tree tree' key value premise

end Flapjack.Misc.BalancedMap
