module

public import Flapjack.Misc.Sptree.MkWf
public import Flapjack.Misc.Sptree.Wf
public import Flapjack.Misc.Sptree.FromList.Domain
public import Flapjack.Misc.SptreeLookup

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

/-- Exact HOL `inter_mk_wf` (`sptreeScript.sml:1341-1349`, `[simp]`):
    intersection commutes with canonicalisation. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "inter_mk_wf"]
theorem sptInter_mkWf {α β : Type} (t1 : Spt α) (t2 : Spt β) :
    sptInter (sptMkWf t1) (sptMkWf t2) = sptMkWf (sptInter t1 t2) := by
  rw [sptEqThm _ _ ⟨sptWfInter _ _, sptWf_mkWf _⟩]
  intro key
  simp only [sptLookup_sptInterCases, sptLookup_mkWf]

/-- Exact HOL `insert_mk_wf` (`sptreeScript.sml:1351-1359`, `[simp]`):
    insertion commutes with canonicalisation. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "insert_mk_wf"]
theorem sptInsert_mkWf {α : Type} (x : Nat) (v : α) (t : Spt α) :
    sptInsert x v (sptMkWf t) = sptMkWf (sptInsert x v t) := by
  rw [sptEqThm _ _ ⟨sptWfInsert x v _ (sptWf_mkWf t), sptWf_mkWf _⟩]
  intro key
  by_cases hkx : key = x
  · subst hkx
    rw [sptLookup_sptInsert_same, sptLookup_mkWf, sptLookup_sptInsert_same]
  · simp only [sptLookup_sptInsert_ne x key v (sptMkWf t) hkx,
      sptLookup_sptInsert_ne x key v t hkx, sptLookup_mkWf]

/-- Exact HOL `delete_mk_wf` (`sptreeScript.sml:1361-1369`, `[simp]`):
    deletion commutes with canonicalisation. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "delete_mk_wf"]
theorem sptDelete_mkWf {α : Type} (x : Nat) (t : Spt α) :
    sptDelete x (sptMkWf t) = sptMkWf (sptDelete x t) := by
  rw [sptEqThm _ _ ⟨sptWfDelete _ x (sptWf_mkWf t), sptWf_mkWf _⟩]
  intro key
  simp only [sptLookup_sptDelete, sptLookup_mkWf]

end Flapjack
