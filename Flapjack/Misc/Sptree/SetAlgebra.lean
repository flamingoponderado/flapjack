module

public import Flapjack.Misc.Sptree.Wf
public import Flapjack.Misc.Disjoint
public import Mathlib.Data.Set.Basic

@[expose] public section

/-!
Extensionality-style laws for sparse-tree intersection, union and domains,
from `hol4/src/finite_maps/sptreeScript.sml`.
-/
namespace Flapjack

/-- Exact HOL `inter_eq` (`sptreeScript.sml:1323-1329`, `[simp]`): two
    intersections are equal exactly when their lookups agree everywhere. HOL
    closes it with `spt_eq_thm` and `wf_inter`; the port does the same through
    the tagged renderings. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "inter_eq"]
theorem sptInterEqIff {α β γ : Type} (t1 : Spt α) (t2 : Spt β) (t3 : Spt α) (t4 : Spt γ) :
    (sptInter t1 t2 = sptInter t3 t4) ↔
      ∀ x, sptLookup x (sptInter t1 t2) = sptLookup x (sptInter t3 t4) :=
  sptEqThm _ _ ⟨sptWfInter t1 t2, sptWfInter t3 t4⟩

/-- Exact HOL `inter_assoc` (`sptreeScript.sml:1386-1393`): intersection
    associates. HOL splits on the three lookups; so does the port. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "inter_assoc"]
theorem sptInterAssoc {α β γ : Type} (t1 : Spt α) (t2 : Spt β) (t3 : Spt γ) :
    sptInter t1 (sptInter t2 t3) = sptInter (sptInter t1 t2) t3 := by
  rw [sptEqThm _ _
    ⟨sptWfInter t1 (sptInter t2 t3), sptWfInter (sptInter t1 t2) t3⟩]
  intro x
  cases h1 : sptLookup x t1
  all_goals cases h2 : sptLookup x t2
  all_goals cases h3 : sptLookup x t3
  all_goals simp_all [sptLookup_sptInterCases]

/-- Exact HOL `domain_eq` (`sptreeScript.sml:1793-1804`): two domains are equal
    exactly when the same keys are absent from both trees. HOL rewrites with
    `domain_lookup` and `EXTENSION`; the port compares the predicate domains
    pointwise through the lookup characterisation. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "domain_eq"]
theorem sptDomainEq {α β : Type} (t1 : Spt α) (t2 : Spt β) :
    (sptDomain t1 = sptDomain t2) ↔
      ∀ k, (sptLookup k t1 = none) ↔ (sptLookup k t2 = none) := by
  have perkey : ∀ k, (sptDomain t1 k = sptDomain t2 k) ↔
      ((sptLookup k t1 = none) ↔ (sptLookup k t2 = none)) := by
    intro k
    cases h1 : sptLookup k t1
    all_goals cases h2 : sptLookup k t2
    all_goals simp [sptDomain, h1, h2]
  rw [funext_iff]
  exact ⟨fun h k => (perkey k).mp (h k), fun h k => (perkey k).mpr (h k)⟩

/-- Exact HOL `union_disjoint_sym` (`sptreeScript.sml:1899-...`): union is
    symmetric on well-formed trees with disjoint domains, in HOL's single
    conjunction premise. HOL inducts on the left tree; the port compares
    lookups: at a key of the first tree the second tree is empty, and at a key
    outside the first tree both sides reduce to the second tree's lookup. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "union_disjoint_sym"]
theorem sptUnionDisjointSym {α : Type} (t1 t2 : Spt α)
    (valid : sptWf t1 = true ∧ sptWf t2 = true ∧
      holDisjoint {k | sptDomain t1 k} {k | sptDomain t2 k}) :
    sptUnion t1 t2 = sptUnion t2 t1 := by
  obtain ⟨wf1, wf2, disjoint⟩ := valid
  rw [sptEqThm _ _ ⟨sptWfUnion t1 t2 ⟨wf1, wf2⟩, sptWfUnion t2 t1 ⟨wf2, wf1⟩⟩]
  intro k
  rw [sptLookup_sptUnion, sptLookup_sptUnion]
  cases h1 : sptLookup k t1 with
  | none =>
      cases h2 : sptLookup k t2
      all_goals simp
  | some v =>
      have inside : sptDomain t1 k := by simp [sptDomain, h1]
      have outside : ¬ sptDomain t2 k := by
        intro present
        exact (inDisjoint {k | sptDomain t1 k} {k | sptDomain t2 k}).mp disjoint
          ⟨k, inside, present⟩
      have h2 : sptLookup k t2 = none := by
        cases h : sptLookup k t2 with
        | none => rfl
        | some u => exact absurd (by simp [sptDomain, h]) outside
      simp [h2]

end Flapjack
