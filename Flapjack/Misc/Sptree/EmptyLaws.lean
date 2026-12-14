module

public import Flapjack.Misc.Sptree
public import Flapjack.Misc.Sptree.Map
public import Mathlib.Data.Set.Basic

@[expose] public section

/-!
The empty-tree laws of `hol4/src/finite_maps/sptreeScript.sml`: intersecting,
unioning, mapping and comparing against `LN`, plus `subspt` reflexivity and its
`LN` clauses.  Each theorem keeps HOL's statement with `isEmpty` read through
`sptIsEmpty` and `domain` through the predicate-valued `sptDomain`.
-/

namespace Flapjack

/-- Exact HOL `inter_LN` (`sptreeScript.sml:243-249`): intersecting with the
    empty tree is empty, with independent value types for the two operands. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "inter_LN"]
theorem sptInter_ln {α β γ : Type} (t : Spt α) :
    (sptIsEmpty (sptInter t (.ln : Spt β)) = true) ∧
      (sptIsEmpty (sptInter (.ln : Spt γ) t) = true) := by
  constructor
  · cases t <;> simp [sptInter, sptIsEmpty]
  · simp [sptInter, sptIsEmpty]

/-- Exact HOL `union_LN` (`sptreeScript.sml:229-235`): the empty tree is the
    identity on both sides of a union. -/
@[simp, hol "hol4/src/finite_maps/sptreeScript.sml" "union_LN"]
theorem sptUnion_ln {α : Type} (t : Spt α) :
    sptUnion t (.ln : Spt α) = t ∧ sptUnion (.ln : Spt α) t = t := by
  constructor
  · cases t <;> simp [sptUnion]
  · simp [sptUnion]

/-- Exact HOL `subspt_refl` (`sptreeScript.sml:257-261`). -/
@[simp, hol "hol4/src/finite_maps/sptreeScript.sml" "subspt_refl"]
theorem sptSubspt_refl {α : Type} (sp : Spt α) : sptSubspt sp sp := by
  intro k hk
  exact ⟨hk, rfl⟩

/-- Exact HOL `subspt_LN` (`sptreeScript.sml:263-270`): the empty tree is a
    submap of everything, and a tree is a submap of it exactly when its domain
    is empty. -/
@[simp, hol "hol4/src/finite_maps/sptreeScript.sml" "subspt_LN"]
theorem sptSubspt_ln {α : Type} (sp : Spt α) :
    sptSubspt (.ln : Spt α) sp ∧
      (sptSubspt sp (.ln : Spt α) ↔ sptDomain sp = (∅ : Set Nat)) := by
  constructor
  · intro k hk
    simp [sptMem, sptDomain] at hk
  · constructor
    · intro h
      ext k
      change sptMem k sp ↔ False
      apply iff_false_intro
      intro hmem
      have h1 : sptMem k (.ln : Spt α) := (h k hmem).1
      simp [sptMem, sptDomain] at h1
    · intro h k hk
      have hmem : sptMem k sp := hk
      have hempty : k ∈ (∅ : Set Nat) := by
        rw [← h]
        exact hmem
      exact absurd hempty (by simp)

/-- Exact HOL `map_LN` (`sptreeScript.sml:272-276`): mapping the empty tree is
    the empty tree, and nothing else maps to it. -/
@[simp, hol "hol4/src/finite_maps/sptreeScript.sml" "map_LN"]
theorem sptMap_ln {α β : Type} (t : Spt α) (f : α → β) :
    (sptMap f t = .ln) ↔ (t = .ln) := by
  cases t with
  | ln => simp [sptMap]
  | ls v => simp [sptMap]
  | bn l r => simp [sptMap]
  | bs l v r => simp [sptMap]

end Flapjack
