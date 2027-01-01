module

public import Flapjack.Misc.BalancedMap.DeleteCorrect.Glue
public import Flapjack.Misc.BalancedMap.LookupSemantics

@[expose] public section

/-!
# Balanced-map `delete` and `lookup_delete` correctness

Ports of HOL `Theorem delete_thm` and `Theorem lookup_delete`
(`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:2071-2126`).
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

/-- Helper induction statement for `delete`, with `cmp` fixed. -/
private theorem delete_aux {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (cmp : κ → κ → Ordering) (tree : Map κ ν) :
    ∀ (key : κ), (goodCmp cmp ∧ invariant cmp tree) →
      invariant cmp (delete cmp key tree) ∧
        toFmap cmp (delete cmp key tree) =
          HolFiniteMapExact.drestrict (toFmap cmp tree)
            ((toFmap cmp tree).domain \ {keySet cmp key}) := by
  induction tree with
  | tip =>
      intro key premise
      obtain ⟨_hgood, _hinv⟩ := premise
      constructor
      · simp [delete, invariant]
      · apply HolFiniteMapExact.ext_lookup
        intro query
        rw [drestrict_domain_erase_lookup]
        by_cases hq : query = keySet cmp key
        · simp [delete, toFmap, hq]
        · simp [delete, toFmap, hq]
  | bin s root rootValue left right ihleft ihright =>
      intro key premise
      obtain ⟨hgood, hinv⟩ := premise
      rcases hinv with ⟨_hs, hlo, hro, hb, hil, hir⟩
      cases hc : cmp key root with
      | lt =>
          simp only [delete, hc]
          have hleft := ihleft key ⟨hgood, hil⟩
          have hloDel : keyOrdered cmp root (delete cmp key left) .gt :=
            keyOrdered_of_toFmap_drestrict cmp root left (delete cmp key left) .gt
              hgood hlo ((toFmap cmp left).domain \ {keySet cmp key}) hleft.2
          have hsizeCases := size_drestrict_domain_erase_cases cmp left
            (delete cmp key left) (keySet cmp key) hgood hil hleft.1 hleft.2
          have halmost : almostBalancedR (size (delete cmp key left)) (size right) := by
            rcases hsizeCases with hs | hs
            · rw [hs]
              exact (almostBalancedRThm (size left) (size right) hb).1
            · rw [hs]
              exact (almostBalancedRThm (size left) (size right) hb).2.2
          have hbalR := balanceRThm root rootValue (delete cmp key left) right cmp
            ⟨hgood, hro, hloDel, halmost, hleft.1, hir⟩
          refine ⟨hbalR.1, ?_⟩
          have hkNotRoot : keySet cmp key ≠ keySet cmp root := by
            intro hset
            have heq := (keySetEq cmp key root hgood).mp hset
            cases hc.symm.trans heq
          have hkNotRight : (toFmap cmp right).lookup (keySet cmp key) = none := by
            by_contra hdef
            have hrootK := cmp_of_keyOrdered_mem cmp hgood root key right .lt hro hdef
            have hrootKgt : cmp root key = .gt := (hgood.2.2.1 root key).mpr hc
            cases hrootK.symm.trans hrootKgt
          have hdelNone :
              (toFmap cmp (delete cmp key left)).lookup (keySet cmp key) = none := by
            rw [hleft.2, drestrict_domain_erase_lookup]
            simp
          apply HolFiniteMapExact.ext_lookup
          intro query
          have hdelLookup (hq : query ≠ keySet cmp key) :
              (toFmap cmp (delete cmp key left)).lookup query =
                (toFmap cmp left).lookup query := by
            rw [hleft.2, drestrict_domain_erase_lookup, ite_eq_right hq]
          rw [hbalR.2, drestrict_domain_erase_lookup]
          by_cases hqk : query = keySet cmp key
          · subst hqk
            rw [ite_eq_left rfl]
            rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, ite_eq_right hkNotRoot,
              HolFiniteMapExact.lookup_union, hdelNone, hkNotRight]
          · rw [ite_eq_right hqk]
            conv_rhs => rw [toFmap_bin_lookup cmp s root rootValue left right query]
            by_cases hqroot : query = keySet cmp root
            · subst hqroot
              rw [ite_eq_left rfl, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                ite_eq_left rfl]
            · rw [ite_eq_right hqroot, HolFiniteMapExact.lookup_updateEq,
                FUPDATE_HOL, ite_eq_right hqroot, HolFiniteMapExact.lookup_union,
                hdelLookup hqk]
              rfl
      | gt =>
          simp only [delete, hc]
          have hright := ihright key ⟨hgood, hir⟩
          have hroDel : keyOrdered cmp root (delete cmp key right) .lt :=
            keyOrdered_of_toFmap_drestrict cmp root right (delete cmp key right) .lt
              hgood hro ((toFmap cmp right).domain \ {keySet cmp key}) hright.2
          have hsizeCases := size_drestrict_domain_erase_cases cmp right
            (delete cmp key right) (keySet cmp key) hgood hir hright.1 hright.2
          have halmost : almostBalancedL (size left) (size (delete cmp key right)) := by
            rcases hsizeCases with hs | hs
            · rw [hs]
              exact (almostBalancedLThm (size left) (size right) hb).1
            · rw [hs]
              exact (almostBalancedLThm (size left) (size right) hb).2.2
          have hbalL := balanceLThm root rootValue left (delete cmp key right) cmp
            ⟨hgood, hlo, hroDel, halmost, hil, hright.1⟩
          refine ⟨hbalL.1, ?_⟩
          have hkNotRoot : keySet cmp key ≠ keySet cmp root := by
            intro hset
            have heq := (keySetEq cmp key root hgood).mp hset
            cases hc.symm.trans heq
          have hkNotLeft : (toFmap cmp left).lookup (keySet cmp key) = none := by
            by_contra hdef
            have hrootK := cmp_of_keyOrdered_mem cmp hgood root key left .gt hlo hdef
            have hrootKlt : cmp root key = .lt := (hgood.2.2.1 key root).mp hc
            cases hrootK.symm.trans hrootKlt
          have hdelNone :
              (toFmap cmp (delete cmp key right)).lookup (keySet cmp key) = none := by
            rw [hright.2, drestrict_domain_erase_lookup]
            simp
          apply HolFiniteMapExact.ext_lookup
          intro query
          have hdelLookup (hq : query ≠ keySet cmp key) :
              (toFmap cmp (delete cmp key right)).lookup query =
                (toFmap cmp right).lookup query := by
            rw [hright.2, drestrict_domain_erase_lookup, ite_eq_right hq]
          rw [hbalL.2, drestrict_domain_erase_lookup]
          by_cases hqk : query = keySet cmp key
          · subst hqk
            rw [ite_eq_left rfl]
            rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, ite_eq_right hkNotRoot,
              HolFiniteMapExact.lookup_union, hkNotLeft, hdelNone]
          · rw [ite_eq_right hqk]
            conv_rhs => rw [toFmap_bin_lookup cmp s root rootValue left right query]
            by_cases hqroot : query = keySet cmp root
            · subst hqroot
              rw [ite_eq_left rfl, HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                ite_eq_left rfl]
            · rw [ite_eq_right hqroot, HolFiniteMapExact.lookup_updateEq,
                FUPDATE_HOL, ite_eq_right hqroot, HolFiniteMapExact.lookup_union,
                hdelLookup hqk]
              rfl
      | eq =>
          simp only [delete, hc]
          have hsep : ∀ ks ks' : Set κ,
              (toFmap cmp left).lookup ks ≠ none ∧
                  (toFmap cmp right).lookup ks' ≠ none →
                keySetCmp2 cmp ks ks' .lt := by
            intro ks ks' hmem
            obtain ⟨x, hx⟩ := toFmapKeySet cmp ks left hmem.1
            obtain ⟨y, hy⟩ := toFmapKeySet cmp ks' right hmem.2
            rw [hx, hy]
            apply (keySetCmp2Thm cmp x y .lt hgood).mpr
            have hxdef : (toFmap cmp left).lookup (keySet cmp x) ≠ none := by
              simpa [hx] using hmem.1
            have hydef : (toFmap cmp right).lookup (keySet cmp y) ≠ none := by
              simpa [hy] using hmem.2
            have hrootX := cmp_of_keyOrdered_mem cmp hgood root x left .gt hlo hxdef
            have hrootY := cmp_of_keyOrdered_mem cmp hgood root y right .lt hro hydef
            have hxroot : cmp x root = .lt := (hgood.2.2.1 root x).mp hrootX
            exact hgood.2.2.2.2.2.2 x root y ⟨hxroot, hrootY⟩
          have hglue := glueThm left right cmp
            ⟨hgood, hil, hir, hsep, hb⟩
          refine ⟨hglue.1, ?_⟩
          have hset : keySet cmp key = keySet cmp root :=
            (keySetEq cmp key root hgood).mpr hc
          rw [hglue.2]
          apply HolFiniteMapExact.ext_lookup
          intro query
          rw [drestrict_domain_erase_lookup]
          have hnoneL : (toFmap cmp left).lookup (keySet cmp key) = none := by
            rw [hset]
            apply lookup_keySet_none_of_keyOrdered cmp hgood root left .gt hlo
            intro hgtEq
            cases hgtEq
          have hnoneR : (toFmap cmp right).lookup (keySet cmp key) = none := by
            rw [hset]
            apply lookup_keySet_none_of_keyOrdered cmp hgood root right .lt hro
            intro hltEq
            cases hltEq
          by_cases hqk : query = keySet cmp key
          · subst hqk
            rw [ite_eq_left rfl, HolFiniteMapExact.lookup_union, hnoneL, hnoneR]
          · rw [ite_eq_right hqk, toFmap_bin_lookup]
            have hqroot : query ≠ keySet cmp root := by
              intro hq
              exact hqk (hq.trans hset.symm)
            rw [ite_eq_right hqroot, HolFiniteMapExact.lookup_union]
            rfl

/-- HOL `delete_thm`: deleting a key preserves the invariant and restricts
the semantic map by removing the comparator-equivalence class of the key.
Length note: HOL is 47 lines (2071-2117); Lean is 183 lines plus 170 lines of
untagged delete-family helper declarations in
`DeleteCorrect/Infrastructure.lean` (353 lines total, about 7.5x, disclosed
over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "delete_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap, Flapjack.HolFiniteMapExact.drestrict])
  (total_function_inhabitants := [κ, ν])]
theorem deleteThm {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (tree : Map κ ν) (cmp : κ → κ → Ordering) (key : κ)
    (premise : goodCmp cmp ∧ invariant cmp tree) :
    invariant cmp (delete cmp key tree) ∧
      toFmap cmp (delete cmp key tree) =
        HolFiniteMapExact.drestrict (toFmap cmp tree)
          ((toFmap cmp tree).domain \ {keySet cmp key}) :=
  delete_aux cmp tree key premise

/-- HOL `lookup_delete`: lookup after deleting a key is unchanged unless the
deleted comparator class equals the queried one.
Length note: HOL is 7 lines (2119-2125); Lean is 19 lines plus the 18-line
shared `drestrict_domain_erase_lookup` helper (37 lines, about 5.3x, disclosed
over 2x); it reuses the tagged `deleteThm` and `lookupThm`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "lookup_delete"
  (total_function_inhabitants := [κ, ν])]
theorem lookupDelete {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (cmp : κ → κ → Ordering) (tree : Map κ ν) (key key' : κ)
    (premise : goodCmp cmp ∧ invariant cmp tree) :
    lookup cmp key (delete cmp key' tree) =
      if cmp key key' = .eq then none else lookup cmp key tree := by
  classical
  obtain ⟨hgood, hinv⟩ := premise
  have hdelete := deleteThm tree cmp key' ⟨hgood, hinv⟩
  rw [lookupThm cmp key (delete cmp key' tree) ⟨hgood, hdelete.1⟩,
    hdelete.2, drestrict_domain_erase_lookup]
  by_cases heq : cmp key key' = .eq
  · have hset : keySet cmp key = keySet cmp key' :=
      (keySetEq cmp key key' hgood).mpr heq
    rw [ite_eq_left hset, ite_eq_left heq]
  · have hset : keySet cmp key ≠ keySet cmp key' := by
      intro hs
      exact heq ((keySetEq cmp key key' hgood).mp hs)
    rw [ite_eq_right hset, ite_eq_right heq]
    rw [lookupThm cmp key tree ⟨hgood, hinv⟩]

end Flapjack.Misc.BalancedMap
