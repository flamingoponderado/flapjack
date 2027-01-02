module

public import Flapjack.FiniteMap.BroadCodec
public import Flapjack.FiniteMap.DomainExact
public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact
public import Flapjack.Misc.FiniteMapApply
public import Flapjack.Misc.Option.Rel

@[expose] public section

/-!
# HOL finite-map relation `fmap_rel`

Counterpart of `fmap_rel_def` in
`HOL/src/finite_maps/finite_mapScript.sml:2722-2725`. `R` is a relation
rendered as `Prop` (HOL's boolean predicates are formulas); `FDOM` is the
canonical defined-lookup domain and `FAPPLY` is `holFapply`, whose
`[Nonempty]` instances render HOL's inhabited types.
-/

namespace Flapjack.HolFiniteMapExact

theorem holFmapAsFiniteSupportParamWitness_fmapRel_f1 {α γ : Type}
    (f1 : HolFiniteMapExact γ α) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup f1) f1.finiteSupport = f1 := by
  cases f1
  rfl

theorem holFmapAsFiniteSupportParamWitness_fmapRel_f2 {β γ : Type}
    (f2 : HolFiniteMapExact γ β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup f2) f2.finiteSupport = f2 := by
  cases f2
  rfl

/-- HOL `fmap_rel_def`: equal domains and related values at every source key.
Length note: HOL is 4 lines (2722-2725); Lean is 9 lines plus two 5-line
witnesses (19 total, about 4.8x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "fmap_rel_def"
  (fmap_as_finite_support_parameters := [f1, f2])
  (total_function_inhabitants := [α, β])]
noncomputable def fmapRel {α β γ : Type} [Nonempty α] [Nonempty β]
    (R : α → β → Prop) (f1 : HolFiniteMapExact γ α)
    (f2 : HolFiniteMapExact γ β) : Prop :=
  f2.domain = f1.domain ∧
    ∀ x, x ∈ f1.domain → R (holFapply f1 x) (holFapply f2 x)

/-- HOL `fmap_rel_OPTREL_FLOOKUP`: the finite-map relation is the pointwise
option relation on lookups.  Length note: HOL is 6 lines (2786-2791); Lean is
79 lines (about 13x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "fmap_rel_OPTREL_FLOOKUP"
  (fmap_as_finite_support_relation := [f1, f2])
  (total_function_inhabitants := [α, β])]
theorem fmapRelOptrelFlookup {α β γ : Type} [Nonempty α] [Nonempty β]
    (R : α → β → Prop) (f1 : HolFiniteMapExact γ α)
    (f2 : HolFiniteMapExact γ β) :
    fmapRel R f1 f2 ↔
      ∀ k : γ, Flapjack.optionRel R (f1.lookup k) (f2.lookup k) := by
  constructor
  · intro h k
    rcases h with ⟨hdom, hrel⟩
    cases h1 : f1.lookup k with
    | none =>
      have h2 : f2.lookup k = none := by
        by_cases hnone : f2.lookup k = none
        · exact hnone
        · have hmem2 : k ∈ f2.domain := hnone
          have hmem1 : k ∈ f1.domain := hdom ▸ hmem2
          exact absurd h1 hmem1
      simp [Flapjack.optionRel, h2]
    | some v1 =>
      have hk : k ∈ f1.domain := by
        change f1.lookup k ≠ none
        rw [h1]
        simp
      have hk2 : k ∈ f2.domain := hdom.symm ▸ hk
      cases h2 : f2.lookup k with
      | none => exact absurd h2 hk2
      | some v2 =>
        have hr : R v1 v2 := by
          have := hrel k hk
          rw [holFapply_of_lookup h1, holFapply_of_lookup h2] at this
          exact this
        exact hr
  · intro h
    constructor
    · ext k
      have hk := h k
      constructor
      · intro hk2
        have h2ne : f2.lookup k ≠ none := hk2
        cases h2 : f2.lookup k with
        | none => exact (h2ne h2).elim
        | some v2 =>
          cases h1 : f1.lookup k with
          | some v1 =>
            change k ∈ f1.domain
            change f1.lookup k ≠ none
            rw [h1]
            simp
          | none => simp [Flapjack.optionRel, h1, h2] at hk
      · intro hk1
        have h1ne : f1.lookup k ≠ none := hk1
        cases h1 : f1.lookup k with
        | none => exact (h1ne h1).elim
        | some v1 =>
          cases h2 : f2.lookup k with
          | none => simp [Flapjack.optionRel, h1, h2] at hk
          | some v2 =>
            change k ∈ f2.domain
            change f2.lookup k ≠ none
            rw [h2]
            simp
    · intro x hx
      have hxne : f1.lookup x ≠ none := hx
      cases h1 : f1.lookup x with
      | none => exact (hxne h1).elim
      | some v1 =>
        have hopt := h x
        rw [h1] at hopt
        cases h2 : f2.lookup x with
        | none => simp [Flapjack.optionRel, h2] at hopt
        | some v2 =>
          have hr : R v1 v2 := by
            simpa [Flapjack.optionRel, h1, h2] using hopt
          rw [holFapply_of_lookup h1, holFapply_of_lookup h2]
          exact hr

/-- HOL `fmap_rel_FLOOKUP_imp`: the pointwise consequences of the map relation
at defined and undefined source lookups.  Length note: HOL is 8 lines
(2793-2800); Lean is 25 lines (about 3.1x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "fmap_rel_FLOOKUP_imp"
  (fmap_as_finite_support_relation := [f1, f2])
  (total_function_inhabitants := [α, β])]
theorem fmapRelFlookupImp {α β γ : Type} [Nonempty α] [Nonempty β]
    (R : α → β → Prop) (f1 : HolFiniteMapExact γ α)
    (f2 : HolFiniteMapExact γ β) (h : fmapRel R f1 f2) :
    (∀ k : γ, f1.lookup k = none → f2.lookup k = none) ∧
      (∀ (k : γ) (v1 : α), f1.lookup k = some v1 →
        ∃ v2 : β, f2.lookup k = some v2 ∧ R v1 v2) := by
  have hopt := (fmapRelOptrelFlookup R f1 f2).mp h
  constructor
  · intro k h1
    have hk := hopt k
    rw [h1] at hk
    cases h2 : f2.lookup k with
    | none => rfl
    | some v => simp [Flapjack.optionRel, h2] at hk
  · intro k v1 h1
    have hk := hopt k
    rw [h1] at hk
    cases h2 : f2.lookup k with
    | none => simp [Flapjack.optionRel, h2] at hk
    | some v2 =>
      exact ⟨v2, rfl, by simpa [Flapjack.optionRel, h1, h2] using hk⟩

/-- HOL `fmap_rel_FUPDATE_same`: updating both related maps with related values
at the same key preserves the relation.  Length note: HOL is 5 lines
(2727-2731); Lean is 23 lines (about 4.6x, disclosed over 2x). -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "fmap_rel_FUPDATE_same"
  (fmap_as_finite_support_relation := [f1, f2])
  (total_function_inhabitants := [α, β])]
theorem fmapRelFupdateSame {α β γ : Type} [DecidableEq γ]
    [Nonempty α] [Nonempty β] (R : α → β → Prop)
    (f1 : HolFiniteMapExact γ α) (f2 : HolFiniteMapExact γ β)
    (v1 : α) (v2 : β) (k : γ)
    (h : fmapRel R f1 f2 ∧ R v1 v2) :
    fmapRel R (f1.updateEq (k, v1)) (f2.updateEq (k, v2)) := by
  obtain ⟨hrel, hv⟩ := h
  have hopt := (fmapRelOptrelFlookup R f1 f2).mp hrel
  apply (fmapRelOptrelFlookup R (f1.updateEq (k, v1))
    (f2.updateEq (k, v2))).mpr
  intro q
  rw [HolFiniteMapExact.lookup_updateEq, HolFiniteMapExact.lookup_updateEq,
    FUPDATE_HOL, FUPDATE_HOL]
  by_cases hq : q = k
  · subst hq
    simp [Flapjack.optionRel, hv]
  · simp only [hq, ite_false]
    exact hopt q

end Flapjack.HolFiniteMapExact
