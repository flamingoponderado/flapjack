module

public import Flapjack.FiniteMap.BroadCodec
public import Flapjack.FiniteMap.DomainExact
public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact
public import Flapjack.Misc.FiniteMapApply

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

end Flapjack.HolFiniteMapExact
