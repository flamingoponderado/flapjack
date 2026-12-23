module

public import Flapjack.Misc.Sptree.Wf
public import Flapjack.Misc.Sptree.SizeInsert
public import Flapjack.Misc.List

@[expose] public section

/-!
HOL's `list_to_num_set` and its two basic laws, from
`hol4/src/finite_maps/sptreeScript.sml`.
-/
namespace Flapjack

/-- Exact HOL `list_to_num_set_def` (`sptreeScript.sml:2026-2029`): the unit
    sparse tree holding a key list's keys, built by right-folded insertions. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "list_to_num_set_def"]
def sptListToNumSet : List Nat → NumSet
  | [] => .ln
  | n :: ns => sptInsert n () (sptListToNumSet ns)

/-- Exact HOL `domain_list_to_num_set` (`sptreeScript.sml:2036-2040`): a key is
    in the domain exactly when it is a member of the list. HOL inducts on the
    list with `full_simp_tac`; the port uses the tagged membership-after-insert
    clause. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "domain_list_to_num_set"]
theorem sptMem_sptListToNumSet (xs : List Nat) (x : Nat) :
    sptMem x (sptListToNumSet xs) ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sptListToNumSet]
  | cons n ns ih => simp [sptListToNumSet, sptMem_sptInsert, ih]

/-- Exact HOL `wf_list_to_num_set` (`sptreeScript.sml:2138-2142`): the key set
    of any list is well formed. HOL marks it `[simp]`; the port leaves the Lean
    simp set unchanged so the attribute difference is recorded here. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "wf_list_to_num_set"]
theorem sptWf_sptListToNumSet (xs : List Nat) :
    sptWf (sptListToNumSet xs) = true := by
  induction xs with
  | nil => simp [sptListToNumSet]
  | cons n ns ih =>
    simp only [sptListToNumSet]
    exact sptWfInsert n () (sptListToNumSet ns) ih

/-- Exact HOL `lookup_list_to_num_set` (`sptreeScript.sml:2055-2060`):
    looking up a key in the key set is membership in the source list. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "lookup_list_to_num_set"]
theorem sptLookup_sptListToNumSet (xs : List Nat) (x : Nat) :
    sptLookup x (sptListToNumSet xs) = if x ∈ xs then some () else none := by
  induction xs with
  | nil => simp [sptListToNumSet]
  | cons n ns ih =>
      by_cases hxn : x = n
      · subst hxn
        simp [sptListToNumSet, sptLookup_sptInsert_same]
      · rw [sptListToNumSet, sptLookup_sptInsert_ne n x () (sptListToNumSet ns) hxn, ih]
        simp [List.mem_cons, hxn]

/-- Exact HOL `list_to_num_set_append` (`sptreeScript.sml:2062-2068`):
    the key set of an append is the union of the key sets. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "list_to_num_set_append"]
theorem sptListToNumSet_append (l1 l2 : List Nat) :
    sptListToNumSet (l1 ++ l2) =
      sptUnion (sptListToNumSet l1) (sptListToNumSet l2) := by
  rw [sptEqThm _ _
    ⟨sptWf_sptListToNumSet (l1 ++ l2),
      sptWfUnion _ _ ⟨sptWf_sptListToNumSet l1, sptWf_sptListToNumSet l2⟩⟩]
  intro x
  rw [sptLookup_sptListToNumSet, sptLookup_sptUnion, sptLookup_sptListToNumSet,
    sptLookup_sptListToNumSet]
  by_cases h1 : x ∈ l1
  · simp [h1, List.mem_append]
  · simp [h1, List.mem_append]

/-- Exact HOL `size_list_to_num_set` (`sptreeScript.sml:2144-2150`): the size
of the key set is the number of distinct keys. HOL inducts on the list with
`nub_def`, `size_insert` and `domain_list_to_num_set`; the port does the same
through the tagged renderings and the reviewed `nub`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "size_list_to_num_set"]
theorem sptSize_sptListToNumSet (ls : List Nat) :
    sptSize (sptListToNumSet ls) = (nub ls).length := by
  induction ls with
  | nil => rfl
  | cons n ns ih =>
      rw [sptListToNumSet, sptSize_sptInsert]
      by_cases hmem : n ∈ ns
      · have inside : sptDomain (sptListToNumSet ns) n :=
          (sptMem_sptListToNumSet ns n).mpr hmem
        rw [ite_eq_left inside, ih]
        simp [nub, hmem]
      · have outside : ¬ sptDomain (sptListToNumSet ns) n := by
          intro present
          exact hmem ((sptMem_sptListToNumSet ns n).mp present)
        rw [ite_eq_right outside, ih]
        simp [nub, hmem]

end Flapjack
