module

public import Flapjack.Misc.BalancedMap.DeleteCorrect.FindMin
public import Flapjack.Misc.BalancedMap.DeleteCorrect.FindMax

@[expose] public section

/-!
# Balanced-map `glue` correctness

Port of HOL `Theorem glue_thm`
(`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:1966-2071`).
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

/-- HOL `glue_thm`: `glue` preserves the invariant and represents the
semantic union of the two input maps.
Length note: HOL is 104 lines (1966-2069); Lean is 160 lines plus 69 lines of
untagged delete-family helper declarations in
`DeleteCorrect/Infrastructure.lean` (229 lines total, about 2.2x, disclosed
over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "glue_thm"
  (fmap_as_finite_support_result_observations := [Flapjack.Misc.BalancedMap.toFmap])
  (total_function_inhabitants := [κ, ν])]
theorem glueThm {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (left right : Map κ ν) (cmp : κ → κ → Ordering)
    (premise : goodCmp cmp ∧ invariant cmp left ∧ invariant cmp right ∧
      (∀ ks ks' : Set κ,
        (toFmap cmp left).lookup ks ≠ none ∧
            (toFmap cmp right).lookup ks' ≠ none →
          keySetCmp2 cmp ks ks' .lt) ∧
      balanced (size left) (size right)) :
    invariant cmp (glue left right) ∧
      toFmap cmp (glue left right) =
        (toFmap cmp left).union (toFmap cmp right) := by
  classical
  obtain ⟨hgood, hinvL, hinvR, hsep, hbal⟩ := premise
  cases left with
  | tip =>
      simp only [glue]
      refine ⟨hinvR, ?_⟩
      apply HolFiniteMapExact.ext_lookup
      intro keys
      simp [toFmap, HolFiniteMapExact.lookup_union]
  | bin ls lroot lvalue lleft lright =>
      cases right with
      | tip =>
          simp only [glue]
          refine ⟨hinvL, ?_⟩
          apply HolFiniteMapExact.ext_lookup
          intro keys
          rw [HolFiniteMapExact.lookup_union]
          cases hleftLookup :
              (toFmap cmp (.bin ls lroot lvalue lleft lright)).lookup keys with
          | none => simp [toFmap]
          | some found => simp
      | bin rs rroot rvalue rleft rright =>
          by_cases hgt : size (.bin ls lroot lvalue lleft lright) >
              size (.bin rs rroot rvalue rleft rright)
          · rw [show glue (.bin ls lroot lvalue lleft lright)
                (.bin rs rroot rvalue rleft rright) =
                (let ((km, m), l') :=
                  deleteFindMax (.bin ls lroot lvalue lleft lright)
                 balanceR km m l' (.bin rs rroot rvalue rleft rright)) by
              simp only [glue, ite_eq_left hgt]]
            cases hrun : deleteFindMax (.bin ls lroot lvalue lleft lright) with
            | mk inner l' =>
                cases inner with
                | mk km m =>
                    obtain ⟨hinvL', horderL', hlookupL, hmapL⟩ :=
                      deleteFindMaxThm (.bin ls lroot lvalue lleft lright) l' km m cmp
                        ⟨hgood, hinvL, by simp [null], hrun⟩
                    have hks : (toFmap cmp (.bin ls lroot lvalue lleft lright)).lookup
                        (keySet cmp km) ≠ none := by
                      rw [hlookupL]
                      simp
                    have hkmMem : km ∈ keySet cmp km := hgood.1 km
                    have hnoneRight :
                        (toFmap cmp (.bin rs rroot rvalue rleft rright)).lookup
                          (keySet cmp km) = none := by
                      by_contra hdefR
                      have hcontr := hsep (keySet cmp km) (keySet cmp km) ⟨hks, hdefR⟩
                      cases (hgood.1 km).symm.trans (hcontr km km ⟨hkmMem, hkmMem⟩)
                    have horderR : keyOrdered cmp km
                        (.bin rs rroot rvalue rleft rright) .lt := by
                      apply (keyOrderedToFmap cmp km
                        (.bin rs rroot rvalue rleft rright) .lt hgood).mpr
                      intro keys hdef query hq
                      exact (hsep (keySet cmp km) keys ⟨hks, hdef⟩)
                        km query ⟨hkmMem, hq⟩
                    have hsizeL' : size l' =
                        size (.bin ls lroot lvalue lleft lright) - 1 :=
                      size_drestrict_domain_erase_of_defined cmp
                        (.bin ls lroot lvalue lleft lright) l' (keySet cmp km)
                        hgood hinvL hinvL' hmapL hks
                    have halmost : almostBalancedR (size l')
                        (size (.bin rs rroot rvalue rleft rright)) := by
                      rw [hsizeL']
                      exact (almostBalancedRThm
                        (size (.bin ls lroot lvalue lleft lright))
                        (size (.bin rs rroot rvalue rleft rright)) hbal).2.2
                    have hbalR := balanceRThm km m l'
                      (.bin rs rroot rvalue rleft rright) cmp
                      ⟨hgood, horderR, horderL', halmost, hinvL', hinvR⟩
                    refine ⟨hbalR.1, ?_⟩
                    apply HolFiniteMapExact.ext_lookup
                    intro query
                    rw [hbalR.2]
                    have hl'Lookup (hq : query ≠ keySet cmp km) :
                        (toFmap cmp l').lookup query =
                          (toFmap cmp (.bin ls lroot lvalue lleft lright)).lookup
                            query := by
                      rw [hmapL, drestrict_domain_erase_lookup, ite_eq_right hq]
                    by_cases hqkm : query = keySet cmp km
                    · subst hqkm
                      rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                        ite_eq_left rfl, HolFiniteMapExact.lookup_union, hlookupL]
                    · rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                        ite_eq_right hqkm, HolFiniteMapExact.lookup_union,
                        HolFiniteMapExact.lookup_union, hl'Lookup hqkm]
          · have hnotgt : ¬ (size (.bin ls lroot lvalue lleft lright) >
                size (.bin rs rroot rvalue rleft rright)) := hgt
            rw [show glue (.bin ls lroot lvalue lleft lright)
                  (.bin rs rroot rvalue rleft rright) =
                  (let ((km, m), r') :=
                    deleteFindMin (.bin rs rroot rvalue rleft rright)
                   balanceL km m (.bin ls lroot lvalue lleft lright) r') by
                simp only [glue, ite_eq_right hnotgt]]
            cases hrun : deleteFindMin (.bin rs rroot rvalue rleft rright) with
            | mk inner r' =>
                cases inner with
                | mk km m =>
                    obtain ⟨hinvR', horderR', hlookupR, hmapR⟩ :=
                      deleteFindMinThm (.bin rs rroot rvalue rleft rright) r' km m cmp
                        ⟨hgood, hinvR, by simp [null], hrun⟩
                    have hks : (toFmap cmp (.bin rs rroot rvalue rleft rright)).lookup
                        (keySet cmp km) ≠ none := by
                      rw [hlookupR]
                      simp
                    have hkmMem : km ∈ keySet cmp km := hgood.1 km
                    have hnoneLeft :
                        (toFmap cmp (.bin ls lroot lvalue lleft lright)).lookup
                          (keySet cmp km) = none := by
                      by_contra hdefL
                      have hcontr := hsep (keySet cmp km) (keySet cmp km) ⟨hdefL, hks⟩
                      cases (hgood.1 km).symm.trans (hcontr km km ⟨hkmMem, hkmMem⟩)
                    have horderL : keyOrdered cmp km
                        (.bin ls lroot lvalue lleft lright) .gt := by
                      apply (keyOrderedToFmap cmp km
                        (.bin ls lroot lvalue lleft lright) .gt hgood).mpr
                      intro keys hdef query hq
                      have hlt := (hsep keys (keySet cmp km)
                        ⟨hdef, hks⟩) query km ⟨hq, hkmMem⟩
                      exact (hgood.2.2.1 km query).mpr hlt
                    have hsizeR' : size r' =
                        size (.bin rs rroot rvalue rleft rright) - 1 :=
                      size_drestrict_domain_erase_of_defined cmp
                        (.bin rs rroot rvalue rleft rright) r' (keySet cmp km)
                        hgood hinvR hinvR' hmapR hks
                    have halmost : almostBalancedL
                        (size (.bin ls lroot lvalue lleft lright)) (size r') := by
                      rw [hsizeR']
                      exact (almostBalancedLThm
                        (size (.bin ls lroot lvalue lleft lright))
                        (size (.bin rs rroot rvalue rleft rright)) hbal).2.2
                    have hbalL := balanceLThm km m
                      (.bin ls lroot lvalue lleft lright) r' cmp
                      ⟨hgood, horderL, horderR', halmost, hinvL, hinvR'⟩
                    refine ⟨hbalL.1, ?_⟩
                    apply HolFiniteMapExact.ext_lookup
                    intro query
                    rw [hbalL.2]
                    have hr'Lookup (hq : query ≠ keySet cmp km) :
                        (toFmap cmp r').lookup query =
                          (toFmap cmp (.bin rs rroot rvalue rleft rright)).lookup
                            query := by
                      rw [hmapR, drestrict_domain_erase_lookup, ite_eq_right hq]
                    by_cases hqkm : query = keySet cmp km
                    · subst hqkm
                      simp [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                        HolFiniteMapExact.lookup_union, hnoneLeft, hlookupR]
                    · rw [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL,
                        ite_eq_right hqkm, HolFiniteMapExact.lookup_union,
                        HolFiniteMapExact.lookup_union, hr'Lookup hqkm]

end Flapjack.Misc.BalancedMap
