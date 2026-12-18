module

public import Flapjack.Misc.Sptree.FromList.Domain
public import Flapjack.Misc.Sptree.SizeInsert
public import Flapjack.Misc.Sptree.Wf

@[expose] public section

/-!
Size and well-formedness of the sequential sparse-tree construction
(`fromList`), the last two `fromList` laws of
`hol4/src/finite_maps/sptreeScript.sml`.
-/
namespace Flapjack

/-- Exact HOL `size_fromList` (`sptreeScript.sml:2794-2798`, `[simp]`): the
    sequential construction stores exactly one value per input element. HOL
    derives it from `size_domain` and `domain_fromList`; the port instead
    inserts one element at a time, using `size_insert` and the fact that the
    new key lies outside the current domain (`domain_fromList`). -/
@[simp, hol "hol4/src/finite_maps/sptreeScript.sml" "size_fromList"]
theorem sptSizeFromList {α : Type} (values : List α) :
    sptSize (sptFromList values) = values.length := by
  induction values using List.reverseRecOn with
  | nil => rfl
  | append_singleton values value ih =>
    have inserted : sptFromList (values ++ [value]) =
        sptInsert values.length value (sptFromList values) := by
      simp only [sptFromList, List.foldl_append, List.foldl_cons, List.foldl_nil,
        fromListFoldIndex, Nat.zero_add]
    rw [inserted, sptSize_sptInsert]
    have houtside : ¬ sptDomain (sptFromList values) values.length := by
      rw [sptDomainFromList]
      simp
    simp [houtside, ih]

/-- Exact HOL `wf_fromList` (`sptreeScript.sml:2125-2136`, `[simp]`): the
    sequential construction is always well formed. HOL runs a fold invariant
    with `wf_insert`; the port states the same fold invariant over the
    starting index and tree. -/
@[simp, hol "hol4/src/finite_maps/sptreeScript.sml" "wf_fromList"]
theorem sptWfFromList {α : Type} (values : List α) :
    sptWf (sptFromList values) = true := by
  have hfold : ∀ (start : Nat) (tree : Spt α), sptWf tree = true →
      sptWf (values.foldl
        (fun (acc : Nat × Spt α) value => (acc.1 + 1, sptInsert acc.1 value acc.2))
        (start, tree)).2 = true := by
    intro start tree hw
    induction values generalizing start tree with
    | nil => simpa using hw
    | cons value values ih =>
      simp only [List.foldl_cons]
      exact ih (start + 1) (sptInsert start value tree) (sptWfInsert start value tree hw)
  simpa [sptFromList] using hfold 0 .ln (by simp)

end Flapjack
