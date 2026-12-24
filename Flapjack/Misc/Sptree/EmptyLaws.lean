module

public import Flapjack.Misc.Sptree
public import Flapjack.Misc.Sptree.Map
public import Flapjack.Misc.Sptree.FromList.Domain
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
  · cases t
    all_goals simp [sptInter, sptIsEmpty]
  · simp [sptInter, sptIsEmpty]

/-- Exact HOL `union_LN` (`sptreeScript.sml:229-235`): the empty tree is the
    identity on both sides of a union. -/
@[simp, hol "hol4/src/finite_maps/sptreeScript.sml" "union_LN"]
theorem sptUnion_ln {α : Type} (t : Spt α) :
    sptUnion t (.ln : Spt α) = t ∧ sptUnion (.ln : Spt α) t = t := by
  constructor
  · cases t
    all_goals simp [sptUnion]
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
        simpa using (congrFun h k).mp hmem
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

/-- Flapjack infrastructure: a size-zero tree answers every lookup with
`none`. Mirrors HOL's `size_zero_empty` induction (`Induct \\ fs [size_def]`),
which is only available here through the structural `sptSize` recursion. -/
private theorem sptLookup_none_of_size_zero {α : Type} :
    ∀ t : Spt α, sptSize t = 0 → ∀ n, sptLookup n t = none
  | .ln, _, _ => rfl
  | .ls _, h, _ => by simp at h
  | .bn l r, h, n => by
      simp only [sptSize_bn] at h
      have hl : sptSize l = 0 := by omega
      have hr : sptSize r = 0 := by omega
      simp only [sptLookup, sptLookup_none_of_size_zero l hl,
        sptLookup_none_of_size_zero r hr]
      simp
  | .bs l v r, h, n => by
      simp only [sptSize_bs] at h
      omega

/-- Flapjack infrastructure: an empty domain of a `BN` node forces the left
subtree's domain to be empty, via the even-key membership clause of
`sptMem_bn`. -/
private theorem sptDomain_eq_empty_of_bn_left {α : Type} {l r : Spt α}
    (h : sptDomain (.bn l r) = (∅ : Set Nat)) :
    sptDomain l = (∅ : Set Nat) := by
  funext m
  apply propext
  constructor
  · intro hm
    have hmem : sptDomain (.bn l r) (2 * m + 2) :=
      (sptMem_bn l r (2 * m + 2)).mpr (Or.inl ⟨m, hm, rfl⟩)
    rw [h] at hmem
    exact hmem
  · intro hf
    exact hf.elim

/-- Flapjack infrastructure: an empty domain of a `BN` node forces the right
subtree's domain to be empty, via the odd-key membership clause of
`sptMem_bn`. -/
private theorem sptDomain_eq_empty_of_bn_right {α : Type} {l r : Spt α}
    (h : sptDomain (.bn l r) = (∅ : Set Nat)) :
    sptDomain r = (∅ : Set Nat) := by
  funext m
  apply propext
  constructor
  · intro hm
    have hmem : sptDomain (.bn l r) (2 * m + 1) :=
      (sptMem_bn l r (2 * m + 1)).mpr (Or.inr ⟨m, hm, rfl⟩)
    rw [h] at hmem
    exact hmem
  · intro hf
    exact hf.elim

/-- Exact HOL `size_zero_empty` (`sptreeScript.sml:278-282`): a tree has
    size zero exactly when its domain is empty. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "size_zero_empty"]
theorem sptSize_eq_zero {α : Type} (x : Spt α) :
    (sptSize x = 0) ↔ (sptDomain x = (∅ : Set Nat)) := by
  constructor
  · intro h
    exact (sptDomain_eq_false x).mpr (sptLookup_none_of_size_zero x h)
  · intro h
    induction x with
    | ln => simp
    | ls v =>
        exfalso
        have h0 : sptDomain (.ls v) 0 := (sptMem_ls 0 v).mpr rfl
        rw [h] at h0
        exact h0
    | bn l r ihl ihr =>
        have hl : sptDomain l = (∅ : Set Nat) :=
          sptDomain_eq_empty_of_bn_left h
        have hr : sptDomain r = (∅ : Set Nat) :=
          sptDomain_eq_empty_of_bn_right h
        simp only [sptSize_bn]
        rw [ihl hl, ihr hr]
    | bs l v r ihl ihr =>
        exfalso
        have h0 : sptDomain (.bs l v r) 0 :=
          (sptMem_bs l v r 0).mpr (Or.inl rfl)
        rw [h] at h0
        exact h0

/-- Exact HOL `domain_sing` (`sptreeScript.sml:672-673`): inserting one
    value into the empty tree gives the singleton domain `{k}`. HOL derives it
    from `domain_insert` at `LN`; the port uses the membership clause of
    `sptMem_sptInsert` with `sptMem_ln`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "domain_sing"]
theorem sptDomain_sptInsert_ln {α : Type} (k : Nat) (v : α) :
    sptDomain (sptInsert k v (.ln : Spt α)) = ({k} : Set Nat) := by
  ext key
  change sptMem key (sptInsert k v (.ln : Spt α)) ↔ key ∈ ({k} : Set Nat)
  rw [sptMem_sptInsert]
  simp

end Flapjack
