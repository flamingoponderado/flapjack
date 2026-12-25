module

public import Flapjack.Misc.Sptree
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Finiteness of the sparse-tree key domain

Flapjack helper for the `misc` ports `tlookup_bij_suff`/`tlookup_bij_iff`: the
key domain of a literal `Spt` tree is finite, which supplies the `FINITE`
premise of the ported `CARD_IMAGE_ID_BIJ` (`Misc/Permutes.lean`). There is no
separate HOL declaration for this fact.
-/

namespace Flapjack

/-- A branch node's even keys are exactly `2 * n + 2` for the left child's keys
and its odd keys exactly `2 * n + 1` for the right child's keys. -/
private theorem evenKey {k : Nat} (h0 : k ≠ 0) (he : k % 2 = 0) :
    2 * ((k - 1) / 2) + 2 = k := by
  omega

private theorem oddKey {k : Nat} (ho : k % 2 ≠ 0) :
    2 * ((k - 1) / 2) + 1 = k := by
  omega

/-- Exact HOL `FINITE_domain` (`hol4/src/finite_maps/sptreeScript.sml:484-486`):
    a sparse tree has finitely many keys. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "FINITE_domain"]
theorem sptDomain_finite {α : Type} (tree : Spt α) :
    Set.Finite {k | sptDomain tree k} := by
  induction tree with
  | ln =>
    have hempty : {k | sptDomain (.ln : Spt α) k} = ∅ := by
      apply Set.ext
      intro k
      simp [sptDomain, sptLookup]
    rw [hempty]
    exact Set.finite_empty
  | ls value =>
    have hsingle : {k | sptDomain (.ls value : Spt α) k} = {0} := by
      apply Set.ext
      intro k
      simp [sptDomain, sptLookup]
    rw [hsingle]
    exact Set.finite_singleton 0
  | bn left right ihLeft ihRight =>
    refine Set.Finite.subset ((ihLeft.image (fun n => 2 * n + 2)).union
      (ihRight.image (fun n => 2 * n + 1))) ?_
    intro k hk
    unfold sptDomain at hk
    by_cases h0 : k = 0
    · rw [h0] at hk
      simp [sptLookup] at hk
    · by_cases he : k % 2 = 0
      · left
        refine ⟨(k - 1) / 2, ?_, ?_⟩
        · unfold sptDomain
          simpa [sptLookup, h0, he] using hk
        · exact evenKey h0 he
      · right
        refine ⟨(k - 1) / 2, ?_, ?_⟩
        · unfold sptDomain
          simpa [sptLookup, h0, he] using hk
        · exact oddKey he
  | bs left value right ihLeft ihRight =>
    refine Set.Finite.subset (((Set.finite_singleton 0).union
      (ihLeft.image (fun n => 2 * n + 2))).union
      (ihRight.image (fun n => 2 * n + 1))) ?_
    intro k hk
    unfold sptDomain at hk
    by_cases h0 : k = 0
    · exact Set.mem_union_left _ (Set.mem_union_left _ (by simpa using h0))
    · by_cases he : k % 2 = 0
      · refine Set.mem_union_left _ (Set.mem_union_right _ ⟨(k - 1) / 2, ?_, ?_⟩)
        · unfold sptDomain
          simpa [sptLookup, h0, he] using hk
        · exact evenKey h0 he
      · refine Set.mem_union_right _ ⟨(k - 1) / 2, ?_, ?_⟩
        · unfold sptDomain
          simpa [sptLookup, h0, he] using hk
        · exact oddKey he

end Flapjack
