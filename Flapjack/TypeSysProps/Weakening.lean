module

public import Flapjack.TypeSysProps.Environment
public import Flapjack.FiniteMap.UnionExact
public import Flapjack.FiniteMap.SubmapExact
public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact

@[expose] public section

/-!
# Constructor-map weakening

The `ctMap` weakening lemmas of `weakeningScript.sml`: `weakCT` is HOL's
`cenv_spec SUBMAP cenv_impl` on the canonical finite-support carrier, and the
cluster proves that a larger constructor map can replace a smaller one in
`nsAll2 (type_ctor ctMap)` hypotheses. HOL states the cluster for arbitrary
`α |-> β` (and `α |-> β # γ`), so the Lean declarations stay polymorphic and
specialise to the constructor map `stamp |-> mlstring list # t list # num` at
the use sites.
-/
namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString Flapjack.HolFiniteMapExact
  Flapjack.SemanticPrimitivesHOL

/-- Original `weakCT_def`: the specification's map is a submap of the
    implementation's. HOL's `SUBMAP` is the canonical lookup-containment
    relation. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weakCT_def"
  (fmap_as_finite_support_parameters := [ctMapImpl, ctMapSpec])]
def weakCT {α β : Type} (ctMapImpl : HolFiniteMapExact α β)
    (ctMapSpec : HolFiniteMapExact α β) : Prop :=
  submap ctMapSpec ctMapImpl

/-- Original `weak_ctMap_lookup` (`weakeningScript.sml:337`): a key defined in
    the specification map is defined with the same value in the implementation
    map. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weak_ctMap_lookup"
  (fmap_as_finite_support_parameters := [ctMap, ctMapImpl])]
theorem weakCtMap_lookup {α β γ : Type} (ctMap : HolFiniteMapExact α (β × γ))
    (ctMapImpl : HolFiniteMapExact α (β × γ))
    (tvs : β) (ts : γ) (stamp : α) (hweak : weakCT ctMapImpl ctMap)
    (hlookup : ctMap.lookup stamp = some (tvs, ts)) :
    ctMapImpl.lookup stamp = some (tvs, ts) :=
  hweak stamp (tvs, ts) hlookup

/-- Original `weakCT_refl` (`weakeningScript.sml:348`): every map weakens
    itself. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weakCT_refl"
  (fmap_as_finite_support_parameters := [ctMap])]
theorem weakCT_refl {α β : Type} (ctMap : HolFiniteMapExact α β) : weakCT ctMap ctMap :=
  submap_refl ctMap

/-- Original `weakCT_trans` (`weakeningScript.sml:355`): map weakening is
    transitive. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weakCT_trans"
  (fmap_as_finite_support_parameters := [C1, C2, C3])]
theorem weakCT_trans {α β : Type} {C1 : HolFiniteMapExact α β} {C2 : HolFiniteMapExact α β}
    {C3 : HolFiniteMapExact α β}
    (h12 : weakCT C1 C2) (h23 : weakCT C2 C3) : weakCT C1 C3 :=
  submap_trans h23 h12

/-- Original `disjoint_env_weakCT` (`weakeningScript.sml:362`): unioning a
    disjoint map on the left keeps the right map's entries, so the right map is
    a submap of the union. HOL's `DISJOINT (FDOM ctMap') (FDOM ctMap)` is the
    pointwise exclusion of defined keys. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "disjoint_env_weakCT"
  (fmap_as_finite_support_parameters := [ctMap, ctMapImpl])]
theorem disjointEnv_weakCT {α β : Type} (ctMap : HolFiniteMapExact α β)
    (ctMapImpl : HolFiniteMapExact α β)
    (hdisj : ∀ stamp, ctMapImpl.lookup stamp ≠ none → ctMap.lookup stamp ≠ none → False) :
    weakCT (ctMapImpl.union ctMap) ctMap := by
  have hdisj' : ∀ stamp, ctMap.lookup stamp ≠ none → ctMapImpl.lookup stamp ≠ none → False :=
    fun stamp hmap hmap' => hdisj stamp hmap' hmap
  exact submap_union ctMap ctMapImpl ctMap (Or.inr ⟨hdisj', submap_refl ctMap⟩)

/-- Original `weakCT2` (`weakeningScript.sml:371`): the left operand of a
    left-biased union is a submap of the union. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weakCT2"
  (fmap_as_finite_support_parameters := [ctMap, ctMapImpl])]
theorem weakCT2 {α β : Type} (ctMap : HolFiniteMapExact α β)
    (ctMapImpl : HolFiniteMapExact α β) :
    weakCT (ctMapImpl.union ctMap) ctMapImpl :=
  submap_union ctMapImpl ctMapImpl ctMap (Or.inl (submap_refl ctMapImpl))

/-- Canonical-map codec witness for the `weakCT_def` implementation map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCT_ctMapImpl {α β : Type}
    (ctMapImpl : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapImpl) ctMapImpl.finiteSupport =
      ctMapImpl := by
  cases ctMapImpl
  rfl

/-- Canonical-map codec witness for the `weakCT_def` specification map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCT_ctMapSpec {α β : Type}
    (ctMapSpec : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapSpec) ctMapSpec.finiteSupport =
      ctMapSpec := by
  cases ctMapSpec
  rfl

/-- Canonical-map codec witness for the `weak_ctMap_lookup` first map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCtMap_lookup_ctMap {α β γ : Type}
    (ctMap : HolFiniteMapExact α (β × γ)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for the `weak_ctMap_lookup` second map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCtMap_lookup_ctMapImpl {α β γ : Type}
    (ctMapImpl : HolFiniteMapExact α (β × γ)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapImpl) ctMapImpl.finiteSupport =
      ctMapImpl := by
  cases ctMapImpl
  rfl

/-- Canonical-map codec witness for the `weakCT_refl` map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCT_refl_ctMap {α β : Type}
    (ctMap : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for the `weakCT_trans` first map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCT_trans_C1 {α β : Type}
    (C1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup C1) C1.finiteSupport = C1 := by
  cases C1
  rfl

/-- Canonical-map codec witness for the `weakCT_trans` second map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCT_trans_C2 {α β : Type}
    (C2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup C2) C2.finiteSupport = C2 := by
  cases C2
  rfl

/-- Canonical-map codec witness for the `weakCT_trans` third map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCT_trans_C3 {α β : Type}
    (C3 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup C3) C3.finiteSupport = C3 := by
  cases C3
  rfl

/-- Canonical-map codec witness for the `disjoint_env_weakCT` right map. -/
theorem holFmapAsFiniteSupportParamWitness_disjointEnv_weakCT_ctMap {α β : Type}
    (ctMap : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for the `disjoint_env_weakCT` left map. -/
theorem holFmapAsFiniteSupportParamWitness_disjointEnv_weakCT_ctMapImpl {α β : Type}
    (ctMapImpl : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapImpl) ctMapImpl.finiteSupport =
      ctMapImpl := by
  cases ctMapImpl
  rfl

/-- Canonical-map codec witness for the `weakCT2` right map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCT2_ctMap {α β : Type}
    (ctMap : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for the `weakCT2` left map. -/
theorem holFmapAsFiniteSupportParamWitness_weakCT2_ctMapImpl {α β : Type}
    (ctMapImpl : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapImpl) ctMapImpl.finiteSupport =
      ctMapImpl := by
  cases ctMapImpl
  rfl

end Flapjack.TypeSysProps
