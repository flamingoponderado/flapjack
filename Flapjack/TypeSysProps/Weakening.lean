module

public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSound.Basic
public import Flapjack.TypeSoundInvariants.CtorMap
public import Flapjack.TypeSoundInvariants.ValueTyping
public import Flapjack.NamespaceProps.Mono
public import Flapjack.NamespaceProps.AppendLookup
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
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.TypeSound
  Flapjack.TypeSoundInvariants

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

/-- Original `weak_def`: the implementation environment has the specification's
    type-abbreviation map and weakens its value and constructor maps. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weak_def"]
def weak (tenvImpl tenvSpec : TypeEnv) : Prop :=
  tenvImpl.t = tenvSpec.t ∧ weakTenv tenvImpl tenvSpec

/-- Original `weak_tenv_extend_dec_tenv` (`weakeningScript.sml:657`): extending
    both environments by the same well-formed declaration environment keeps the
    weakening, because the shared part is appended on the left on both sides.
    HOL derives `weak_tenv tenv1 tenv1` from `weak_tenv_refl` and combines the two
    sub-relations with `nsSub_nsAppend2`. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weak_tenv_extend_dec_tenv"]
theorem weakTenv_extendDecTenv (tenv1 tenv2 tenv3 : TypeEnv)
    (hok : tenvValOk tenv1.v) (hweak : weakTenv tenv2 tenv3) :
    weakTenv (extendDecTenv tenv1 tenv2) (extendDecTenv tenv1 tenv3) := by
  have hrefl := weakTenv_refl tenv1 hok
  refine ⟨?_, ?_⟩
  · exact nsSub_nsAppend2 tschemeInst2 tenv1.v tenv3.v tenv2.v ⟨hrefl.1, hweak.1⟩
  · exact nsSub_nsAppend2 (fun _ (x y : List MlString × List SemanticT × TypeIdent) => x = y)
      tenv1.c tenv3.c tenv2.c ⟨hrefl.2, hweak.2⟩

/-- Original `weak_extend_dec_tenv` (`weakeningScript.sml:666`): the environment
    weakening is preserved by extending both environments by the same
    well-formed declaration environment. The type-abbreviation component is
    shared, so its equality is immediate. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weak_extend_dec_tenv"]
theorem weak_extendDecTenv (tenv1 tenv2 tenv3 : TypeEnv)
    (hok : tenvOk tenv1) (hweak : weak tenv2 tenv3) :
    weak (extendDecTenv tenv1 tenv2) (extendDecTenv tenv1 tenv3) := by
  obtain ⟨htEq, hweakTenv⟩ := hweak
  refine ⟨?_, weakTenv_extendDecTenv tenv1 tenv2 tenv3 hok.1 hweakTenv⟩
  simp [extendDecTenv, htEq]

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

/-- Original `gt_0` (`weakeningScript.sml:327`): every natural number is at
    least zero. HOL closes it with `decide_tac`; Lean uses `Nat.zero_le`. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "gt_0"]
theorem gt_0 (x : Nat) : x ≥ 0 := Nat.zero_le x

/-- Original `type_tenv_ctor_weakening` (`weakeningScript.sml:378`): replacing a
    constructor map by a wider one keeps every `nsAll2 (type_ctor ctMap)`
    hypothesis. HOL applies `nsAll2_mono` with the pointwise implication
    discharged by `FLOOKUP_SUBMAP`; Lean applies the same lemma and discharges
    the implication with `weakCtMap_lookup`. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_tenv_ctor_weakening"
  (fmap_as_finite_support_parameters := [ctMap, ctMapImpl])]
theorem typeTenvCtor_weakening {α β γ δ ε ζ : Type} [DecidableEq ε] [DecidableEq ζ]
    (ctMap : HolFiniteMapExact α (β × List γ × δ))
    (tenvC : Namespace ε ζ (β × List γ × δ)) (envC : Namespace ε ζ (Nat × α))
    (ctMapImpl : HolFiniteMapExact α (β × List γ × δ))
    (hweak : weakCT ctMapImpl ctMap)
    (hall : nsAll2 (typeCtor ctMap) envC tenvC) :
    nsAll2 (typeCtor ctMapImpl) envC tenvC := by
  refine nsAll2_mono (typeCtor ctMap) (typeCtor ctMapImpl) ?_ envC tenvC hall
  intro id v w h
  exact ⟨weakCtMap_lookup ctMap ctMapImpl w.1 (w.2.1, w.2.2) v.2 hweak h.1, h.2⟩

/-- Original `type_tenv_val_weakening_lemma` (`weakeningScript.sml:396`): a value
    environment whose entries type under any weaker constructor and store map
    also types under the two implementation maps at the entry's own variable
    count. HOL's inner binders `tvs'`, `ctMap'` and `tenvS'` shadow the outer
    implementation binders; Lean names them `tvs'`, `ctors` and `store` to keep
    the two apart, which is alpha-equivalent. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_tenv_val_weakening_lemma"
  (fmap_as_finite_support_parameters := [ctMap, tenvS, ctMapImpl, tenvSImpl])]
theorem typeTenvVal_weakening_lemma {α β : Type} [DecidableEq α] [DecidableEq β]
    (ctMap : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
      (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT)
    (tenvV : Namespace α β (Nat × SemanticT))
    (envV : Namespace α β Flapjack.SemanticPrimitivesHOL.Value)
    (ctMapImpl : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
      (List MlString × List SemanticT × TypeIdent))
    (tenvSImpl : HolFiniteMapExact Nat StoreT)
    (hweakCT : weakCT ctMapImpl ctMap) (hweakS : weakS tenvSImpl tenvS)
    (hall : nsAll2 (fun _ (v : Flapjack.SemanticPrimitivesHOL.Value) (entry : Nat × SemanticT) =>
        ∀ (tvs' : Nat) (ctors : CtorTypes) (store : StoreTypes),
          (entry.1 = 0 ∨ entry.1 = tvs') → weakCT ctors ctMap → weakS store tenvS →
            TypeV tvs' ctors store v entry.2) envV tenvV) :
    nsAll2 (fun _ (v : Flapjack.SemanticPrimitivesHOL.Value) (entry : Nat × SemanticT) =>
      TypeV entry.1 ctMapImpl tenvSImpl v entry.2) envV tenvV := by
  refine nsAll2_mono _ _ ?_ envV tenvV hall
  intro id v w h
  exact h w.1 ctMapImpl tenvSImpl (Or.inr rfl) hweakCT hweakS

/-- Canonical-map codec witness for `type_tenv_ctor_weakening`'s spec map. -/
theorem holFmapAsFiniteSupportParamWitness_typeTenvCtor_weakening_ctMap {α β γ δ : Type}
    (ctMap : HolFiniteMapExact α (β × List γ × δ)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for `type_tenv_ctor_weakening`'s impl map. -/
theorem holFmapAsFiniteSupportParamWitness_typeTenvCtor_weakening_ctMapImpl {α β γ δ : Type}
    (ctMapImpl : HolFiniteMapExact α (β × List γ × δ)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapImpl) ctMapImpl.finiteSupport =
      ctMapImpl := by
  cases ctMapImpl
  rfl

/-- Canonical-map codec witness for `type_tenv_val_weakening_lemma`'s spec ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeTenvVal_weakening_lemma_ctMap
    (ctMap : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
      (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for `type_tenv_val_weakening_lemma`'s spec store map. -/
theorem holFmapAsFiniteSupportParamWitness_typeTenvVal_weakening_lemma_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Canonical-map codec witness for `type_tenv_val_weakening_lemma`'s impl ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeTenvVal_weakening_lemma_ctMapImpl
    (ctMapImpl : HolFiniteMapExact Flapjack.SemanticPrimitivesHOL.Stamp
      (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapImpl) ctMapImpl.finiteSupport =
      ctMapImpl := by
  cases ctMapImpl
  rfl

/-- Canonical-map codec witness for `type_tenv_val_weakening_lemma`'s impl store map. -/
theorem holFmapAsFiniteSupportParamWitness_typeTenvVal_weakening_lemma_tenvSImpl
    (tenvSImpl : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvSImpl) tenvSImpl.finiteSupport =
      tenvSImpl := by
  cases tenvSImpl
  rfl

end Flapjack.TypeSysProps
