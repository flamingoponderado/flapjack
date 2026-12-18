module

public import Flapjack.Misc.Sptree

@[expose] public section

namespace Flapjack

/-- Full HOL domain-and-lookup characterization of subspt. The untagged
predicate rendering above uses this exact characteristic-set equation; this
is the original theorem, rather than a tag on an unrelated definition. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "subspt_def"]
theorem sptSubsptDef {α : Type} (first second : Spt α) :
    sptSubspt first second ↔
      ∀ key, sptMem key first →
        sptMem key second ∧ sptLookup key second = sptLookup key first := Iff.rfl

/-- Full original pointwise lookup characterization, over arbitrary values. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "subspt_lookup"]
theorem sptSubsptLookup {α : Type} (first second : Spt α) :
    sptSubspt first second ↔
      ∀ key value, sptLookup key first = some value → sptLookup key second = some value := by
  constructor
  · intro relation key value lookup
    have member : sptMem key first := by simp [sptMem, sptDomain, lookup]
    have equality := (relation key member).2
    simpa only [lookup] using equality
  · intro lookup key member
    cases found : sptLookup key first with
    | none => simp [sptMem, sptDomain, found] at member
    | some value =>
      have target := lookup key value found
      exact ⟨by simp [sptMem, sptDomain, target], target⟩

/-- Full original subspt transitivity, without extra carrier assumptions. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "subspt_trans"]
theorem sptSubsptTrans {α : Type} (first second third : Spt α)
    (relation : sptSubspt first second ∧ sptSubspt second third) :
    sptSubspt first third := by
  intro key member
  obtain ⟨middleMember, firstEq⟩ := relation.1 key member
  obtain ⟨lastMember, secondEq⟩ := relation.2 key middleMember
  exact ⟨lastMember, secondEq.trans firstEq⟩

/-- Full original left-biased union monotonicity. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "subspt_union"]
theorem sptSubsptUnion {α : Type} (first second : Spt α) :
    sptSubspt first (sptUnion first second) := by
  rw [sptSubsptLookup]
  intro key value lookup
  rw [sptLookup_sptUnion, lookup]

/-- Full original union-fold monotonicity. List order, left accumulator, generic
payload and the actual native sptUnion are retained. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "subspt_FOLDL_union"]
theorem sptSubsptFoldlUnion {α : Type} (trees : List (Spt α)) (initial : Spt α) :
    sptSubspt initial (trees.foldl sptUnion initial) := by
  induction trees generalizing initial with
  | nil =>
      intro key member
      exact ⟨member, rfl⟩
  | cons first rest ih =>
      exact sptSubsptTrans initial (sptUnion initial first)
        (rest.foldl sptUnion (sptUnion initial first))
        ⟨sptSubsptUnion initial first, ih (sptUnion initial first)⟩

/-- Original `subspt_same_insert_subspt` (`pan_commonPropsScript.sml`): inserting
    the same key into both unit-valued trees preserves the submap relation. -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml" "subspt_same_insert_subspt"]
theorem sptSubspt_insert_same (p q : NumSet) (n : Nat) (h : sptSubspt p q) :
    sptSubspt (sptInsert n () p) (sptInsert n () q) := by
  rw [sptSubsptLookup] at h ⊢
  intro key value lookup
  by_cases hn : key = n
  · subst hn
    rw [sptLookup_sptInsert_same] at lookup
    obtain rfl := Option.some.inj lookup
    exact sptLookup_sptInsert_same key () q
  · rw [sptLookup_sptInsert_ne n key () p hn] at lookup
    rw [sptLookup_sptInsert_ne n key () q hn]
    exact h key value lookup

/-- Original `subspt_insert` (`pan_commonPropsScript.sml`): a tree is a submap of
    itself with one more key inserted. -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml" "subspt_insert"]
theorem sptSubspt_insert_self (p : NumSet) (n : Nat) :
    sptSubspt p (sptInsert n () p) := by
  rw [sptSubsptLookup]
  intro key value lookup
  by_cases hn : key = n
  · subst hn
    rw [sptLookup_sptInsert_same]
  · rw [sptLookup_sptInsert_ne n key () p hn]
    exact lookup

/-- Original `subspt_right_insert_subspt` (`pan_commonPropsScript.sml`):
    inserting into the larger tree keeps the submap relation. -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml" "subspt_right_insert_subspt"]
theorem sptSubspt_insert_right (p q : NumSet) (n : Nat) (h : sptSubspt p q) :
    sptSubspt p (sptInsert n () q) := by
  rw [sptSubsptLookup] at h ⊢
  intro key value lookup
  by_cases hn : key = n
  · subst hn
    rw [sptLookup_sptInsert_same]
  · rw [sptLookup_sptInsert_ne n key () q hn]
    exact h key value lookup

/-- Original `subspt_same_insert_cancel` (`pan_commonPropsScript.sml`): the
    interleaved `n, m, n` insertions on the smaller tree still map into
    `m, n` insertions on the larger one. -/
@[hol "cakeml/pancake/semantics/pan_commonPropsScript.sml" "subspt_same_insert_cancel"]
theorem sptSubspt_insert_cancel (p q : NumSet) (n m : Nat) (h : sptSubspt p q) :
    sptSubspt (sptInsert n () (sptInsert m () (sptInsert n () p)))
      (sptInsert m () (sptInsert n () q)) := by
  rw [sptSubsptLookup] at h ⊢
  intro key value lookup
  by_cases hn : key = n
  · subst hn
    rw [sptLookup_sptInsert_same] at lookup
    obtain rfl := Option.some.inj lookup
    by_cases hm : key = m
    · subst hm
      rw [sptLookup_sptInsert_same]
    · rw [sptLookup_sptInsert_ne m key () (sptInsert key () q) hm]
      rw [sptLookup_sptInsert_same]
  · rw [sptLookup_sptInsert_ne n key () (sptInsert m () (sptInsert n () p)) hn] at lookup
    by_cases hm : key = m
    · subst hm
      rw [sptLookup_sptInsert_same] at lookup
      obtain rfl := Option.some.inj lookup
      rw [sptLookup_sptInsert_same]
    · rw [sptLookup_sptInsert_ne m key () (sptInsert n () p) hm,
        sptLookup_sptInsert_ne n key () p hn] at lookup
      rw [sptLookup_sptInsert_ne m key () (sptInsert n () q) hm,
        sptLookup_sptInsert_ne n key () q hn]
      exact h key value lookup

end Flapjack
