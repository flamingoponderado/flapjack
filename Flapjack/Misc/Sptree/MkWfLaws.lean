module

public import Flapjack.Misc.Sptree.MkWf
public import Flapjack.Misc.Sptree.Wf
public import Flapjack.Misc.Sptree.FromList.Domain

@[expose] public section

/-!
Laws of the canonicalising `mk_wf` traversal of
`hol4/src/finite_maps/sptreeScript.sml`.
-/
namespace Flapjack

/-- Flapjack infrastructure: under well-formedness a branch node does not
    collapse, so the smart constructor rebuilds the original node. -/
private theorem mkBN_eq_bn_of_wf {α : Type} {l r : Spt α}
    (valid : sptWf (.bn l r) = true) : sptMkBN l r = .bn l r := by
  cases l
  all_goals cases r
  all_goals simp_all [sptMkBN, sptWf, sptIsEmpty]

/-- Flapjack infrastructure: under well-formedness a value-bearing branch node
    does not collapse either. -/
private theorem mkBS_eq_bs_of_wf {α : Type} {l : Spt α} {v : α} {r : Spt α}
    (valid : sptWf (.bs l v r) = true) : sptMkBS l v r = .bs l v r := by
  cases l
  all_goals cases r
  all_goals simp_all [sptMkBS, sptWf, sptIsEmpty]

/-- Flapjack infrastructure: well-formedness of a branch node gives both
    children's well-formedness. -/
private theorem wf_bn_parts {α : Type} {l r : Spt α}
    (valid : sptWf (.bn l r) = true) : sptWf l = true ∧ sptWf r = true := by
  cases l
  all_goals cases r
  all_goals simp_all [sptWf, sptIsEmpty]

/-- Flapjack infrastructure: the same for a value-bearing branch node. -/
private theorem wf_bs_parts {α : Type} {l : Spt α} {v : α} {r : Spt α}
    (valid : sptWf (.bs l v r) = true) : sptWf l = true ∧ sptWf r = true := by
  cases l
  all_goals cases r
  all_goals simp_all [sptWf, sptIsEmpty]

/-- Exact HOL `domain_mk_wf` (`sptreeScript.sml:1313-1315`, `[simp]`):
    canonicalising a tree leaves its domain unchanged. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "domain_mk_wf"]
theorem sptDomain_mkWf {α : Type} (t : Spt α) :
    sptDomain (sptMkWf t) = sptDomain t := by
  funext key
  simp only [sptDomain, sptLookup_mkWf]

/-- Exact HOL `mk_wf_eq` (`sptreeScript.sml:1317-1321`, `[simp]`):
    canonicalised trees are equal exactly when all lookups agree. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "mk_wf_eq"]
theorem sptMkWf_eq {α : Type} (t1 t2 : Spt α) :
    (sptMkWf t1 = sptMkWf t2) ↔ ∀ x, sptLookup x t1 = sptLookup x t2 := by
  rw [sptEqThm _ _ ⟨sptWf_mkWf t1, sptWf_mkWf t2⟩]
  simp only [sptLookup_mkWf]

/-- Exact HOL `wf_mk_id` (`sptreeScript.sml:1301-1304`, `[simp]`): on a
    well-formed tree canonicalisation is the identity. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "wf_mk_id"]
theorem sptMkWf_eq_self {α : Type} (t : Spt α) (valid : sptWf t = true) :
    sptMkWf t = t := by
  induction t with
  | ln => rfl
  | ls v => rfl
  | bn l r ihl ihr =>
      obtain ⟨wfL, wfR⟩ := wf_bn_parts valid
      simp only [sptMkWf, ihl wfL, ihr wfR]
      exact mkBN_eq_bn_of_wf valid
  | bs l v r ihl ihr =>
      obtain ⟨wfL, wfR⟩ := wf_bs_parts valid
      simp only [sptMkWf, ihl wfL, ihr wfR]
      exact mkBS_eq_bs_of_wf valid

/-- Exact HOL `union_mk_wf` (`sptreeScript.sml:1331-1338`, `[simp]`): union
    commutes with canonicalisation. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "union_mk_wf"]
theorem sptUnion_mkWf {α : Type} (t1 t2 : Spt α) :
    sptUnion (sptMkWf t1) (sptMkWf t2) = sptMkWf (sptUnion t1 t2) := by
  rw [sptEqThm _ _ ⟨sptWfUnion _ _ ⟨sptWf_mkWf t1, sptWf_mkWf t2⟩, sptWf_mkWf _⟩]
  intro x
  rw [sptLookup_sptUnion, sptLookup_mkWf, sptLookup_mkWf, sptLookup_mkWf,
    sptLookup_sptUnion]

end Flapjack
