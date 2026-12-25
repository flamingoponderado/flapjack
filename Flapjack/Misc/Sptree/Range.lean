module

public import Flapjack.Misc.Sptree
public import Flapjack.Misc.Sptree.Wf
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

@[expose] public section

/-!
# HOL `sptree` range, shape equality and misc `range` lemmas

Counterparts of `cakeml/misc/miscScript.sml`'s `range_def`, `range_insert`,
`range_insert_SUBSET` and `eq_shape_def` over the tagged `Spt` carrier. The
`Set` imports live in this module rather than in `Flapjack.Misc.Sptree`, whose
importers are numerous and sensitive to the simp set.
-/

namespace Flapjack

/-- Exact HOL `range_def`: the set of values stored in a sparse tree. -/
@[hol "cakeml/misc/miscScript.sml" "range_def"]
def sptRange {α : Type} (tree : Spt α) : Set α := {v | ∃ n, sptLookup n tree = some v}

/-- Original `range_insert_SUBSET`: inserting a value keeps the range inside the
old range plus the new value. -/
@[hol "cakeml/misc/miscScript.sml" "range_insert_SUBSET"]
theorem rangeInsertSubset {α : Type} (n : Nat) (l : α) (fml : Spt α) :
    sptRange (sptInsert n l fml) ⊆ insert l (sptRange fml) := by
  intro w hw
  obtain ⟨m, hm⟩ := hw
  by_cases h : m = n
  · subst h
    rw [sptLookup_sptInsert_same] at hm
    rw [Set.mem_insert_iff]
    exact Or.inl (Option.some.inj hm.symm)
  · rw [sptLookup_sptInsert_ne n m l fml h] at hm
    exact Set.mem_insert_of_mem l ⟨m, hm⟩

/-- Original `range_insert`: inserting a value at an absent key adds exactly
that value to the range. -/
@[hol "cakeml/misc/miscScript.sml" "range_insert"]
theorem rangeInsert {α : Type} (n : Nat) (fml : Spt α) (l : α)
    (h : ¬ sptDomain fml n) : sptRange (sptInsert n l fml) = insert l (sptRange fml) := by
  apply Set.Subset.antisymm
  · exact rangeInsertSubset n l fml
  · intro w hw
    rw [Set.mem_insert_iff] at hw
    rcases hw with heq | hw
    · rw [heq]
      exact ⟨n, sptLookup_sptInsert_same n l fml⟩
    · obtain ⟨m, hm⟩ := hw
      have hne : m ≠ n := by
        intro heq
        apply h
        rw [← heq]
        exact (sptDomain_iff_lookup fml m).mpr ⟨w, hm⟩
      refine ⟨m, ?_⟩
      rw [sptLookup_sptInsert_ne n m l fml hne]
      exact hm

/-- Exact HOL `eq_shape_def`: the two trees have the same shape, comparing only
the branch structure and ignoring stored values. -/
@[hol "cakeml/misc/miscScript.sml" "eq_shape_def"]
def sptEqShape {α β : Type} : Spt α → Spt β → Bool
  | .ln, .ln => true
  | .ls _, .ls _ => true
  | .bn l1 l2, .bn r1 r2 => sptEqShape l1 r1 && sptEqShape l2 r2
  | .bs l1 _ l2, .bs r1 _ r2 => sptEqShape l1 r1 && sptEqShape l2 r2
  | _, _ => false

/-- Original `range_insert_2`: a value in the range after insertion is either
in the old range or the inserted value. -/
@[hol "cakeml/misc/miscScript.sml" "range_insert_2"]
theorem rangeInsert2 {α : Type} (C : α) (n : Nat) (l : α) (fml : Spt α) :
    C ∈ sptRange (sptInsert n l fml) → C ∈ sptRange fml ∨ C = l := by
  intro h
  have hsub := rangeInsertSubset n l fml h
  rw [Set.mem_insert_iff] at hsub
  rcases hsub with heq | hmem
  · exact Or.inr heq
  · exact Or.inl hmem

/-- Flapjack infrastructure: a tree has the same shape as itself. -/
theorem sptEqShape_refl {α : Type} (t : Spt α) : sptEqShape t t = true := by
  induction t with
  | ln => rfl
  | ls _ => rfl
  | bn l r ihl ihr => simp [sptEqShape, ihl, ihr]
  | bs l _ r ihl ihr => simp [sptEqShape, ihl, ihr]

/-- Original `spt_eq`: two trees are equal exactly when they have the same shape
and every key/value of the left tree is also a key/value of the right tree. -/
@[hol "cakeml/misc/miscScript.sml" "spt_eq"]
theorem sptEq {α : Type} (t1 t2 : Spt α) :
    t1 = t2 ↔ sptEqShape t1 t2 = true ∧
      (∀ k v, sptLookup k t1 = some v → sptLookup k t2 = some v) := by
  induction t1 generalizing t2 with
  | ln =>
    cases t2
    all_goals simp [sptEqShape, sptLookup]
  | ls v =>
    cases t2
    all_goals simp [sptEqShape, sptLookup, eq_comm]
  | bn l r ihl ihr =>
      cases t2 with
      | ln => simp [sptEqShape, sptLookup]
      | ls _ => simp [sptEqShape, sptLookup]
      | bs _ _ _ => simp [sptEqShape, sptLookup]
      | bn r1 r2 =>
        simp only [sptEqShape, Bool.and_eq_true, Spt.bn.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨sptEqShape_refl _, sptEqShape_refl _⟩, fun k v h => h⟩
        · rintro ⟨⟨hs1, hs2⟩, hlook⟩
          have hl : l = r1 := (ihl r1).mpr ⟨hs1, fun j v hv => by
            have := hlook (2 * j + 2) v
            rw [sptLookup_left_bn, sptLookup_left_bn] at this
            exact this hv⟩
          have hr : r = r2 := (ihr r2).mpr ⟨hs2, fun j v hv => by
            have := hlook (2 * j + 1) v
            rw [sptLookup_right_bn, sptLookup_right_bn] at this
            exact this hv⟩
          exact ⟨hl, hr⟩
  | bs l v r ihl ihr =>
      cases t2 with
      | ln => simp [sptEqShape, sptLookup]
      | ls _ => simp [sptEqShape, sptLookup]
      | bn _ _ => simp [sptEqShape, sptLookup]
      | bs r1 v2 r2 =>
        simp only [sptEqShape, Bool.and_eq_true, Spt.bs.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨⟨sptEqShape_refl _, sptEqShape_refl _⟩, fun k w h => h⟩
        · rintro ⟨⟨hs1, hs2⟩, hlook⟩
          have hv : v = v2 := by
            have h0 := hlook 0 v (by simp [sptLookup])
            simpa [sptLookup, eq_comm] using h0
          have hl : l = r1 := (ihl r1).mpr ⟨hs1, fun j w hw => by
            have := hlook (2 * j + 2) w
            rw [sptLookup_left_bs, sptLookup_left_bs] at this
            exact this hw⟩
          have hr : r = r2 := (ihr r2).mpr ⟨hs2, fun j w hw => by
            have := hlook (2 * j + 1) w
            rw [sptLookup_right_bs, sptLookup_right_bs] at this
            exact this hw⟩
          exact ⟨hl, hv, hr⟩

end Flapjack
