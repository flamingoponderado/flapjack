module

public import Flapjack.Misc.Sptree.Wf
public import Flapjack.Misc.Sptree.SizeInsert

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

end Flapjack
