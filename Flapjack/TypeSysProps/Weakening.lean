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
public import Flapjack.TypeSystemHOL.Patterns
public import Flapjack.TypeSystemHOL.Expressions
public import Flapjack.TypeSysProps.TenvValExp
public import Flapjack.TypeSysProps.DeclTypingTenvOk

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
    (tvs : β) (ts : γ) (stamp : α)
    (h : weakCT ctMapImpl ctMap ∧ ctMap.lookup stamp = some (tvs, ts)) :
    ctMapImpl.lookup stamp = some (tvs, ts) :=
  h.1 stamp (tvs, ts) h.2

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
    (h : weakCT C1 C2 ∧ weakCT C2 C3) : weakCT C1 C3 :=
  submap_trans h.2 h.1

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
    (h : tenvValOk tenv1.v ∧ weakTenv tenv2 tenv3) :
    weakTenv (extendDecTenv tenv1 tenv2) (extendDecTenv tenv1 tenv3) := by
  obtain ⟨hok, hweak⟩ := h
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
    (h : tenvOk tenv1 ∧ weak tenv2 tenv3) :
    weak (extendDecTenv tenv1 tenv2) (extendDecTenv tenv1 tenv3) := by
  obtain ⟨hok, hweak⟩ := h
  obtain ⟨htEq, hweakTenv⟩ := hweak
  refine ⟨?_, weakTenv_extendDecTenv tenv1 tenv2 tenv3 ⟨hok.1, hweakTenv⟩⟩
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
    (h : weakCT ctMapImpl ctMap ∧ nsAll2 (typeCtor ctMap) envC tenvC) :
    nsAll2 (typeCtor ctMapImpl) envC tenvC := by
  refine nsAll2_mono (typeCtor ctMap) (typeCtor ctMapImpl) ?_ envC tenvC h.2
  intro id v w hw
  exact ⟨weakCtMap_lookup ctMap ctMapImpl w.1 (w.2.1, w.2.2) v.2 ⟨h.1, hw.1⟩, hw.2⟩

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
    (h : weakCT ctMapImpl ctMap ∧ weakS tenvSImpl tenvS ∧
      nsAll2 (fun _ (v : Flapjack.SemanticPrimitivesHOL.Value) (entry : Nat × SemanticT) =>
        ∀ (tvs' : Nat) (ctors : CtorTypes) (store : StoreTypes),
          (entry.1 = 0 ∨ entry.1 = tvs') ∧ weakCT ctors ctMap ∧ weakS store tenvS →
            TypeV tvs' ctors store v entry.2) envV tenvV) :
    nsAll2 (fun _ (v : Flapjack.SemanticPrimitivesHOL.Value) (entry : Nat × SemanticT) =>
      TypeV entry.1 ctMapImpl tenvSImpl v entry.2) envV tenvV := by
  obtain ⟨hweakCT, hweakS, hall⟩ := h
  refine nsAll2_mono _ _ ?_ envV tenvV hall
  intro id v w hw
  exact hw w.1 ctMapImpl tenvSImpl ⟨Or.inr rfl, hweakCT, hweakS⟩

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

/-- Weakening monotonicity of `checkFreevars` over an element list: every element
that passes at `tvs` also passes at a larger `tvs'`. -/
private theorem allCheckFreevarsMono (ts : List SemanticT) (tvs tvs' : Nat)
    (h : ts.all (checkFreevars tvs []) = true) (hle : tvs ≤ tvs') :
    ts.all (checkFreevars tvs' []) = true := by
  rw [List.all_eq_true] at h ⊢
  intro t ht
  exact checkFreevarsAdd tvs [] t (h t ht) tvs' hle

/-- `type_p_weakening` for the `TypeP` judgement: pattern typing survives the
replacement of the constructor environment by a weaker one and a larger variable
count. Proof by recursion on the `TypeP` derivation (HOL `type_p_weakening`'s
`Induct_on \`TypeP ...\``). -/
private theorem typeP_weakening_P (tvs : Nat) (tenv : TypeEnv)
    (p : AstHOL.Pat) (t : SemanticT) (bindings : List (MlString × SemanticT))
    (h : TypeP tvs tenv p t bindings) :
    ∀ (tenvImpl : TypeEnv) (tvs' : Nat), tvs' ≥ tvs → weak tenvImpl tenv →
      TypeP tvs' tenvImpl p t bindings := by
  refine @TypeP.rec tvs tenv
    (fun p t bindings _ => ∀ (tenvImpl : TypeEnv) (tvs' : Nat),
      tvs' ≥ tvs → weak tenvImpl tenv → TypeP tvs' tenvImpl p t bindings)
    (fun ps ts bindings _ => ∀ (tenvImpl : TypeEnv) (tvs' : Nat),
      tvs' ≥ tvs → weak tenvImpl tenv → TypePs tvs' tenvImpl ps ts bindings)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p t bindings h
  case refine_1 =>
    intro t free tenvImpl tvs' hle hweak
    exact .any tvs' tenvImpl t (checkFreevarsAdd tvs [] t free tvs' hle)
  case refine_2 =>
    intro name t free tenvImpl tvs' hle hweak
    exact .var tvs' tenvImpl name t (checkFreevarsAdd tvs [] t free tvs' hle)
  case refine_3 =>
    intro n tenvImpl tvs' hle hweak
    exact .intLit tvs' tenvImpl n
  case refine_4 =>
    intro c tenvImpl tvs' hle hweak
    exact .charLit tvs' tenvImpl c
  case refine_5 =>
    intro s tenvImpl tvs' hle hweak
    exact .stringLit tvs' tenvImpl s
  case refine_6 =>
    intro w tenvImpl tvs' hle hweak
    exact .word8Lit tvs' tenvImpl w
  case refine_7 =>
    intro w tenvImpl tvs' hle hweak
    exact .word64Lit tvs' tenvImpl w
  case refine_8 =>
    intro name ps types params id args bindings free arity typed lookup ih tenvImpl tvs' hle hweak
    have hfree' := allCheckFreevarsMono args tvs tvs' free hle
    have hlookup' := eLookupC_weak name tenv tenvImpl params types id ⟨hweak.2, lookup⟩
    exact .constructor tvs' tenvImpl name ps types params id args bindings
      hfree' arity (ih tenvImpl tvs' hle hweak) hlookup'
  case refine_9 =>
    intro ps types bindings typed ih tenvImpl tvs' hle hweak
    exact .tuple tvs' tenvImpl ps types bindings (ih tenvImpl tvs' hle hweak)
  case refine_10 =>
    intro p t bindings typed ih tenvImpl tvs' hle hweak
    exact .reference tvs' tenvImpl p t bindings (ih tenvImpl tvs' hle hweak)
  case refine_11 =>
    intro p name t bindings typed ih tenvImpl tvs' hle hweak
    exact .asPattern tvs' tenvImpl p name t bindings (ih tenvImpl tvs' hle hweak)
  case refine_12 =>
    intro p t bindings free names typed ih tenvImpl tvs' hle hweak
    have names' : checkTypeNames tenvImpl.t t = true := by
      rwa [hweak.1]
    have ih' := ih tenvImpl tvs' hle hweak
    rw [← hweak.1] at ih'
    have step := TypeP.annotation tvs' tenvImpl p t bindings free names' ih'
    rwa [hweak.1] at step
  case refine_13 =>
    intro tenvImpl tvs' hle hweak
    exact .nil tvs' tenvImpl
  case refine_14 =>
    intro p ps t ts bindings rest head tail ihHead ihTail tenvImpl tvs' hle hweak
    exact .cons tvs' tenvImpl p ps t ts bindings rest
      (ihHead tenvImpl tvs' hle hweak) (ihTail tenvImpl tvs' hle hweak)

/-- `type_p_weakening` for the `TypePs` judgement: the list analogue, by induction
on the pattern list. -/
private theorem typeP_weakening_Ps (tvs : Nat) (tenv : TypeEnv)
    (ps : List AstHOL.Pat) (ts : List SemanticT) (bindings : List (MlString × SemanticT))
    (h : TypePs tvs tenv ps ts bindings) :
    ∀ (tenvImpl : TypeEnv) (tvs' : Nat), tvs' ≥ tvs → weak tenvImpl tenv →
      TypePs tvs' tenvImpl ps ts bindings := by
  induction ps generalizing ts bindings with
  | nil =>
    intro tenvImpl tvs' hle hweak
    cases h
    exact .nil tvs' tenvImpl
  | cons p ps ih =>
    intro tenvImpl tvs' hle hweak
    cases h
    rename_i head tail
    exact .cons tvs' tenvImpl p ps _ _ _ _
      (typeP_weakening_P tvs tenv p _ _ head tenvImpl tvs' hle hweak)
      (ih _ _ tail tenvImpl tvs' hle hweak)

/-- HOL `type_p_weakening`: both the `TypeP` and the `TypePs` judgement are
monotone in the constructor environment (weaker) and in the variable count
(larger). -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_p_weakening"]
theorem typeP_weakening :
    (∀ (tvs : Nat) (tenv : TypeEnv) (p : AstHOL.Pat) (t : SemanticT)
        (bindings : List (MlString × SemanticT)),
        TypeP tvs tenv p t bindings →
        ∀ (tenvImpl : TypeEnv) (tvs' : Nat), (tvs' ≥ tvs ∧ weak tenvImpl tenv) →
          TypeP tvs' tenvImpl p t bindings) ∧
    (∀ (tvs : Nat) (tenv : TypeEnv) (ps : List AstHOL.Pat) (ts : List SemanticT)
        (bindings : List (MlString × SemanticT)),
        TypePs tvs tenv ps ts bindings →
        ∀ (tenvImpl : TypeEnv) (tvs' : Nat), (tvs' ≥ tvs ∧ weak tenvImpl tenv) →
          TypePs tvs' tenvImpl ps ts bindings) :=
  ⟨fun tvs tenv p t bindings h tenvImpl tvs' hprem =>
      typeP_weakening_P tvs tenv p t bindings h tenvImpl tvs' hprem.1 hprem.2,
    fun tvs tenv ps ts bindings h tenvImpl tvs' hprem =>
      typeP_weakening_Ps tvs tenv ps ts bindings h tenvImpl tvs' hprem.1 hprem.2⟩

/-- Proof helper for `type_e_weakening_lem`, in curried-premise form. The tagged
theorem below states the source's conjunction premise; this helper keeps the
mutual induction reusable inside this module. -/
private theorem typeE_weakening_lem_aux :
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (e : AstHOL.Exp) (t : SemanticT),
        TypeE tenv tenvE e t →
        ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp), weak tenv' tenv → weakTenvE tenvE' tenvE →
          TypeE tenv' tenvE' e t) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (es : List AstHOL.Exp) (ts : List SemanticT),
        TypeEs tenv tenvE es ts →
        ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp), weak tenv' tenv → weakTenvE tenvE' tenvE →
          TypeEs tenv' tenvE' es ts) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp)
        (funs : List (MlString × MlString × AstHOL.Exp)) (bindings : List (MlString × SemanticT)),
        TypeFuns tenv tenvE funs bindings →
        ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp), weak tenv' tenv → weakTenvE tenvE' tenvE →
          TypeFuns tenv' tenvE' funs bindings) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro tenv tenvE e t typed
    let P := fun (tenvE : TenvValExp) (e : AstHOL.Exp) (t : SemanticT)
      (_ : TypeE tenv tenvE e t) =>
      ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp), weak tenv' tenv → weakTenvE tenvE' tenvE →
        TypeE tenv' tenvE' e t
    let Ps := fun (tenvE : TenvValExp) (es : List AstHOL.Exp) (ts : List SemanticT)
      (_ : TypeEs tenv tenvE es ts) =>
      ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp), weak tenv' tenv → weakTenvE tenvE' tenvE →
        TypeEs tenv' tenvE' es ts
    let Pf := fun (tenvE : TenvValExp) (funs : List (MlString × MlString × AstHOL.Exp))
      (bindings : List (MlString × SemanticT)) (_ : TypeFuns tenv tenvE funs bindings) =>
      ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp), weak tenv' tenv → weakTenvE tenvE' tenvE →
        TypeFuns tenv' tenvE' funs bindings
    let Pb := fun (tenvE : TenvValExp) (input output : SemanticT)
      (clauses : List (AstHOL.Pat × AstHOL.Exp))
      (_ : TypeBranches tenv tenvE input output clauses) =>
      ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp), weak tenv' tenv → weakTenvE tenvE' tenvE →
        TypeBranches tenv' tenvE' input output clauses
    first
    | refine TypeE.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pf) (motive_4 := Pb)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    | refine TypeEs.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pf) (motive_4 := Pb)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    | refine TypeFuns.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pf) (motive_4 := Pb)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    all_goals dsimp only [P, Ps, Pf, Pb]
    case refine_1 =>
      intro localEnv n tenv' tenvE' hweak hweakE
      exact .intLit tenv' tenvE' n
    case refine_2 =>
      intro localEnv c tenv' tenvE' hweak hweakE
      exact .charLit tenv' tenvE' c
    case refine_3 =>
      intro localEnv s tenv' tenvE' hweak hweakE
      exact .stringLit tenv' tenvE' s
    case refine_4 =>
      intro localEnv w tenv' tenvE' hweak hweakE
      exact .word8Lit tenv' tenvE' w
    case refine_5 =>
      intro localEnv w tenv' tenvE' hweak hweakE
      exact .word64Lit tenv' tenvE' w
    case refine_6 =>
      intro localEnv w tenv' tenvE' hweak hweakE
      exact .float64Lit tenv' tenvE' w
    case refine_7 =>
      intro localEnv e t free h ih tenv' tenvE' hweak hweakE
      exact .raise tenv' tenvE' e t (weakTenvE_freevars localEnv tenvE' [] t ⟨hweakE, free⟩)
        (ih tenv' tenvE' hweak hweakE)
    case refine_8 =>
      intro localEnv e clauses t h nonempty hb ih ihb tenv' tenvE' hweak hweakE
      exact .handle tenv' tenvE' e clauses t (ih tenv' tenvE' hweak hweakE) nonempty
        (ihb tenv' tenvE' hweak hweakE)
    case refine_9 =>
      intro localEnv name es params id args types free arity h lookup ih tenv' tenvE' hweak hweakE
      have free' : args.all (checkFreevars (numTvs tenvE') []) = true := by
        rw [List.all_eq_true] at free ⊢
        intro ty ht
        exact checkFreevarsAdd (numTvs localEnv) [] ty (free ty ht) (numTvs tenvE') hweakE.1
      exact .constructor tenv' tenvE' name es params id args types free' arity
        (ih tenv' tenvE' hweak hweakE)
        (eLookupC_weak name tenv tenv' params types id ⟨hweak.2, lookup⟩)
    case refine_10 =>
      intro localEnv es types h ih tenv' tenvE' hweak hweakE
      exact .tuple tenv' tenvE' es types (ih tenv' tenvE' hweak hweakE)
    case refine_11 =>
      intro localEnv name t args tvs arity free lookup tenv' tenvE' hweak hweakE
      have free' : args.all (checkFreevars (numTvs tenvE') []) = true := by
        rw [List.all_eq_true] at free ⊢
        intro ty ht
        exact checkFreevarsAdd (numTvs localEnv) [] ty (free ty ht) (numTvs tenvE') hweakE.1
      cases hlv : lookupVarE name localEnv with
      | some val =>
        obtain ⟨tvs0, t0⟩ := val
        have hsame : (tvs0, t0) = (tvs, t) := by
          simpa [lookupVar, hlv] using lookup
        obtain ⟨rfl, rfl⟩ := hsame
        have hlv' : lookupVarE name tenvE' = some (tvs, t) := by
          cases name with
          | short n =>
            have h0 : tveLookup n 0 localEnv = some (tvs, t) := by
              simpa [lookupVarE] using hlv
            simpa [lookupVarE] using (hweakE.2 n 0 tvs t).mp h0
          | long m n => simp [lookupVarE] at hlv
        have hfind' : lookupVar name tenvE' tenv' = some (tvs, t) := by
          simp [lookupVar, hlv']
        exact .var tenv' tenvE' name t args tvs arity free' hfind'
      | none =>
        have hspec : nsLookup tenv.v name = some (tvs, t) := by
          simpa [lookupVar, hlv] using lookup
        have hlv' : lookupVarE name tenvE' = none := by
          cases name with
          | long m n => simp [lookupVarE]
          | short n =>
            have h0 : tveLookup n 0 localEnv = none := by
              simpa [lookupVarE] using hlv
            cases h1 : tveLookup n 0 tenvE' with
            | none => simp [lookupVarE, h1]
            | some v =>
              obtain ⟨tvs1, t1⟩ := v
              have h2 : tveLookup n 0 localEnv = some (tvs1, t1) :=
                (hweakE.2 n 0 tvs1 t1).mpr h1
              rw [h0] at h2
              exact absurd h2 (by simp)
        obtain ⟨tvs', t', hfind, hinst⟩ := eLookupV_weak name tenv tenv' tvs t ⟨hweak.2, hspec⟩
        obtain ⟨subst, hlen, hclosed, hall, hsub⟩ := hinst
        have hfind' : lookupVar name tenvE' tenv' = some (tvs', t') := by
          simp [lookupVar, hlv', hfind]
        have hlen' : tvs' = (subst.map (deBruijnSubst 0 args)).length := by
          simp [hlen]
        have hfree'' : (subst.map (deBruijnSubst 0 args)).all
            (checkFreevars (numTvs tenvE') []) = true := by
          rw [List.all_eq_true] at hall ⊢
          intro s hs
          obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs
          have hspec0 : checkFreevars args.length [] s0 = true := by
            rw [← arity]
            exact hall s0 hs0
          exact deBruijnSubstCheckFreevars2 (numTvs tenvE') [] s0 args () () ⟨hspec0, free'⟩
        have hty : deBruijnSubst 0 (subst.map (deBruijnSubst 0 args)) t' =
            deBruijnSubst 0 args t := by
          have h2 := (deBruijnSubst2 (α := Unit) (β := Unit)).1 t' 0 subst args ()
            (hlen ▸ hclosed)
          rw [deBruijnInc_zero.2 args 0, hsub] at h2
          exact h2.symm
        exact hty ▸ .var tenv' tenvE' name t' (subst.map (deBruijnSubst 0 args)) tvs'
          hlen' hfree'' hfind'
    case refine_12 =>
      intro localEnv name body t₁ t₂ free h ih tenv' tenvE' hweak hweakE
      exact .fn tenv' tenvE' name body t₁ t₂
        (weakTenvE_freevars localEnv tenvE' [] t₁ ⟨hweakE, free⟩)
        (ih tenv' (.bindName name 0 t₁ tenvE') hweak
          (weakTenvE_bind localEnv tenvE' name 0 t₁ hweakE))
    case refine_13 =>
      intro localEnv op es ts t h operator free ih tenv' tenvE' hweak hweakE
      exact .app tenv' tenvE' op es ts t (ih tenv' tenvE' hweak hweakE) operator
        (weakTenvE_freevars localEnv tenvE' [] t ⟨hweakE, free⟩)
    case refine_14 =>
      intro localEnv op e₁ e₂ h1 h2 ih1 ih2 tenv' tenvE' hweak hweakE
      exact .log tenv' tenvE' op e₁ e₂ (ih1 tenv' tenvE' hweak hweakE)
        (ih2 tenv' tenvE' hweak hweakE)
    case refine_15 =>
      intro localEnv guard yes no t h1 h2 h3 ih1 ih2 ih3 tenv' tenvE' hweak hweakE
      exact .if_ tenv' tenvE' guard yes no t (ih1 tenv' tenvE' hweak hweakE)
        (ih2 tenv' tenvE' hweak hweakE) (ih3 tenv' tenvE' hweak hweakE)
    case refine_16 =>
      intro localEnv e clauses t₁ t₂ h nonempty hb ih ihb tenv' tenvE' hweak hweakE
      exact .match_ tenv' tenvE' e clauses t₁ t₂ (ih tenv' tenvE' hweak hweakE) nonempty
        (ihb tenv' tenvE' hweak hweakE)
    case refine_17 =>
      intro localEnv name e₁ e₂ t₁ t₂ hv hb ihv ihb tenv' tenvE' hweak hweakE
      exact .let_ tenv' tenvE' name e₁ e₂ t₁ t₂ (ihv tenv' tenvE' hweak hweakE)
        (ihb tenv' (optBindName name 0 t₁ tenvE') hweak
          (weakTenvE_opt_bind localEnv tenvE' name 0 t₁ hweakE))
    case refine_18 =>
      intro localEnv funs e t bindings hf hb ihf ihb tenv' tenvE' hweak hweakE
      exact .letrec tenv' tenvE' funs e t bindings
        (ihf tenv' (bindVarList 0 bindings tenvE') hweak
          (weakTenvE_bind_var_list bindings localEnv tenvE' 0 hweakE))
        (ihb tenv' (bindVarList 0 bindings tenvE') hweak
          (weakTenvE_bind_var_list bindings localEnv tenvE' 0 hweakE))
    case refine_19 =>
      intro localEnv e t free names h ih tenv' tenvE' hweak hweakE
      have names' : checkTypeNames tenv'.t t = true := by rwa [hweak.1]
      have ih' := ih tenv' tenvE' hweak hweakE
      rw [← hweak.1] at ih'
      have step := TypeE.annotation tenv' tenvE' e t free names' ih'
      rwa [hweak.1] at step
    case refine_20 =>
      intro localEnv e loc t h ih tenv' tenvE' hweak hweakE
      exact .location tenv' tenvE' e loc t (ih tenv' tenvE' hweak hweakE)
    case refine_21 =>
      intro localEnv tenv' tenvE' hweak hweakE
      exact .nil tenv' tenvE'
    case refine_22 =>
      intro localEnv e es t ts hh ht ihh iht tenv' tenvE' hweak hweakE
      exact .cons tenv' tenvE' e es t ts (ihh tenv' tenvE' hweak hweakE)
        (iht tenv' tenvE' hweak hweakE)
    case refine_23 =>
      intro localEnv tenv' tenvE' hweak hweakE
      exact .nil tenv' tenvE'
    case refine_24 =>
      intro localEnv name arg body funs bs t₁ t₂ free h ht unique ih iht tenv' tenvE' hweak hweakE
      exact .cons tenv' tenvE' name arg body funs bs t₁ t₂
        (weakTenvE_freevars localEnv tenvE' [] (.app [t₁, t₂] 4) ⟨hweakE, free⟩)
        (ih tenv' (.bindName arg 0 t₁ tenvE') hweak
          (weakTenvE_bind localEnv tenvE' arg 0 t₁ hweakE))
        (iht tenv' tenvE' hweak hweakE) unique
    case refine_25 =>
      intro localEnv input output tenv' tenvE' hweak hweakE
      exact .nil tenv' tenvE' input output
    case refine_26 =>
      intro localEnv input output p body rest bs nd pattern h ht ih iht tenv' tenvE' hweak hweakE
      have pattern' := typeP_weakening.1 (numTvs localEnv) tenv p input bs pattern
        tenv' (numTvs tenvE') ⟨hweakE.1, hweak⟩
      exact .cons tenv' tenvE' input output p body rest bs nd pattern'
        (ih tenv' (bindVarList 0 bs tenvE') hweak
          (weakTenvE_bind_var_list bs localEnv tenvE' 0 hweakE))
        (iht tenv' tenvE' hweak hweakE)

/-- HOL `type_e_weakening`: the weakening monotonicity of the three typing
judgements, stated with all environments quantified up front. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_e_weakening"]
theorem typeE_weakening :
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (e : AstHOL.Exp) (t : SemanticT)
        (tenv' : TypeEnv) (tenvE' : TenvValExp),
        TypeE tenv tenvE e t ∧ weak tenv' tenv ∧ weakTenvE tenvE' tenvE →
          TypeE tenv' tenvE' e t) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (es : List AstHOL.Exp) (ts : List SemanticT)
        (tenv' : TypeEnv) (tenvE' : TenvValExp),
        TypeEs tenv tenvE es ts ∧ weak tenv' tenv ∧ weakTenvE tenvE' tenvE →
          TypeEs tenv' tenvE' es ts) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp)
        (funs : List (MlString × MlString × AstHOL.Exp)) (bindings : List (MlString × SemanticT))
        (tenv' : TypeEnv) (tenvE' : TenvValExp),
        TypeFuns tenv tenvE funs bindings ∧ weak tenv' tenv ∧ weakTenvE tenvE' tenvE →
          TypeFuns tenv' tenvE' funs bindings) :=
  ⟨fun tenv tenvE e t tenv' tenvE' ⟨h, hweak, hweakE⟩ =>
      typeE_weakening_lem_aux.1 tenv tenvE e t h tenv' tenvE' hweak hweakE,
    fun tenv tenvE es ts tenv' tenvE' ⟨h, hweak, hweakE⟩ =>
      typeE_weakening_lem_aux.2.1 tenv tenvE es ts h tenv' tenvE' hweak hweakE,
    fun tenv tenvE funs bindings tenv' tenvE' ⟨h, hweak, hweakE⟩ =>
      typeE_weakening_lem_aux.2.2 tenv tenvE funs bindings h tenv' tenvE' hweak hweakE⟩

/-- Original `type_e_weakening_lem` (`weakeningScript.sml:222`, local):
expression, expression-list and function typing are monotone in the constructor
environment (weaker) and in the local environment (weaker). The source proves
this by `ho_match_mp_tac type_e_ind`; Lean recurses over the mutual block
`TypeE`, `TypeEs`, `TypeFuns`, `TypeBranches` with one motive per family. The
pattern premise of the branch rules is discharged by `typeP_weakening`, and
every environment-sensitive premise (`checkFreevars`, `lookup_var`, constructor
lookup) is transported with the ported weakening lemmas. HOL's proof is 84
lines; this port is 208 lines (8 own plus 200 private-helper lines from
`typeE_weakening_lem_aux`, about 2.5x) because the mutual induction keeps one
explicit case lemma per constructor. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_e_weakening_lem"]
theorem type_e_weakening_lem :
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (e : AstHOL.Exp) (t : SemanticT),
        TypeE tenv tenvE e t →
        ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp),
          (weak tenv' tenv ∧ weakTenvE tenvE' tenvE) → TypeE tenv' tenvE' e t) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (es : List AstHOL.Exp) (ts : List SemanticT),
        TypeEs tenv tenvE es ts →
        ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp),
          (weak tenv' tenv ∧ weakTenvE tenvE' tenvE) → TypeEs tenv' tenvE' es ts) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp)
        (funs : List (MlString × MlString × AstHOL.Exp)) (bindings : List (MlString × SemanticT)),
        TypeFuns tenv tenvE funs bindings →
        ∀ (tenv' : TypeEnv) (tenvE' : TenvValExp),
          (weak tenv' tenv ∧ weakTenvE tenvE' tenvE) → TypeFuns tenv' tenvE' funs bindings) := by
  constructor
  · intro tenv tenvE e t typed tenv' tenvE' hweak
    exact typeE_weakening_lem_aux.1 tenv tenvE e t typed tenv' tenvE' hweak.1 hweak.2
  · constructor
    · intro tenv tenvE es ts typed tenv' tenvE' hweak
      exact typeE_weakening_lem_aux.2.1 tenv tenvE es ts typed tenv' tenvE' hweak.1 hweak.2
    · intro tenv tenvE funs bindings typed tenv' tenvE' hweak
      exact typeE_weakening_lem_aux.2.2 tenv tenvE funs bindings typed tenv' tenvE' hweak.1 hweak.2

/-- Local-environment weakening for a type-variable bind at a larger variable
count: the source's `weak_tenvE_bind_tvar2` (weakeningScript.sml:113, local) supplies
exactly this for a closed, well-formed environment, which is the shape used by
`type_v_weakening`'s closure and recursion-closure rules. The increment is
irrelevant in a zero-bound environment by `tveLookup_no_tvs`. -/
private theorem weakTenvE_bindTvar_le (localEnv : TenvValExp) (tvs tvs' : Nat)
    (hok : tenvValExpOk localEnv) (hclosed : numTvs localEnv = 0) (hle : tvs ≤ tvs') :
    weakTenvE (bindTvar tvs' localEnv) (bindTvar tvs localEnv) := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : tvs = 0
    · subst h0
      simp [bindTvar, hclosed]
    · have h1 : tvs' ≠ 0 := by omega
      simp only [bindTvar, ite_eq_right h0, ite_eq_right h1, numTvs]
      omega
  · intro n inc l t
    by_cases h0 : tvs = 0
    · subst h0
      have hl : bindTvar 0 localEnv = localEnv := by simp [bindTvar]
      rw [hl]
      by_cases h1 : tvs' = 0
      · subst h1
        simp [bindTvar]
      · simp only [bindTvar, ite_eq_right h1, tveLookup]
        rw [tveLookup_no_tvs inc l localEnv n t ⟨hok, hclosed⟩,
          tveLookup_no_tvs (inc + tvs') l localEnv n t ⟨hok, hclosed⟩]
    · have h1 : tvs' ≠ 0 := by omega
      simp only [bindTvar, ite_eq_right h0, ite_eq_right h1, tveLookup]
      rw [tveLookup_no_tvs (inc + tvs) l localEnv n t ⟨hok, hclosed⟩,
        tveLookup_no_tvs (inc + tvs') l localEnv n t ⟨hok, hclosed⟩]

/-- Proof body for the tagged `type_v_weakening` theorem (Flapjack proof
    infrastructure, not a separate HOL declaration). -/
private theorem typeV_weakening_lem :
    ∀ (tvs : Nat)
      (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (store : HolFiniteMapExact Nat StoreT) (v : Value) (t : SemanticT),
      TypeV tvs ctors store v t →
      ∀ (tvs' : Nat)
        (ctorsImpl : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
        (storeImpl : HolFiniteMapExact Nat StoreT),
        (tvs = 0 ∨ tvs = tvs') → weakCT ctorsImpl ctors → weakS storeImpl store →
          TypeV tvs' ctorsImpl storeImpl v t := by
  intro tvs ctors store v t typed
  let P := fun (tvs : Nat) (ctors : CtorTypes) (store : StoreTypes) (v : Value) (t : SemanticT)
    (_ : TypeV tvs ctors store v t) =>
    ∀ (tvs' : Nat) (ctorsImpl : CtorTypes) (storeImpl : StoreTypes),
      (tvs = 0 ∨ tvs = tvs') → weakCT ctorsImpl ctors → weakS storeImpl store →
        TypeV tvs' ctorsImpl storeImpl v t
  let Ps := fun (tvs : Nat) (ctors : CtorTypes) (store : StoreTypes) (vs : List Value)
    (ts : List SemanticT) (_ : TypeVList tvs ctors store vs ts) =>
    ∀ (tvs' : Nat) (ctorsImpl : CtorTypes) (storeImpl : StoreTypes),
      (tvs = 0 ∨ tvs = tvs') → weakCT ctorsImpl ctors → weakS storeImpl store →
        TypeVList tvs' ctorsImpl storeImpl vs ts
  let Pe := fun (ctors : CtorTypes) (store : StoreTypes)
    (values : Namespace MlString MlString Value)
    (types : Namespace MlString MlString (Nat × SemanticT))
    (_ : TypeVEnv ctors store values types) =>
    ∀ (ctorsImpl : CtorTypes) (storeImpl : StoreTypes),
      weakCT ctorsImpl ctors → weakS storeImpl store → TypeVEnv ctorsImpl storeImpl values types
  refine TypeV.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pe)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
  all_goals dsimp only [P, Ps, Pe]
  case refine_1 =>
    intro tvs ctors store n tvs' ctors' store' hdisj hweakCT hweakS
    exact .intLit tvs' ctors' store' n
  case refine_2 =>
    intro tvs ctors store c tvs' ctors' store' hdisj hweakCT hweakS
    exact .charLit tvs' ctors' store' c
  case refine_3 =>
    intro tvs ctors store s tvs' ctors' store' hdisj hweakCT hweakS
    exact .stringLit tvs' ctors' store' s
  case refine_4 =>
    intro tvs ctors store w tvs' ctors' store' hdisj hweakCT hweakS
    exact .word8Lit tvs' ctors' store' w
  case refine_5 =>
    intro tvs ctors store w tvs' ctors' store' hdisj hweakCT hweakS
    exact .word64Lit tvs' ctors' store' w
  case refine_6 =>
    intro tvs ctors store w tvs' ctors' store' hdisj hweakCT hweakS
    exact .float64Lit tvs' ctors' store' w
  case refine_7 =>
    intro tvs ctors store vs ps sp args types id free arity values lookup ih tvs' ctI stI hd hwc hws
    have hle : tvs ≤ tvs' := by
      rcases hd with h | h
      all_goals omega
    have free' : args.all (checkFreevars tvs' []) = true := by
      rw [List.all_eq_true] at free ⊢
      intro ty ht
      exact checkFreevarsAdd tvs [] ty (free ty ht) tvs' hle
    exact .constructor tvs' ctI stI vs ps sp args types id free' arity
      (ih tvs' ctI stI hd hwc hws)
      (weakCtMap_lookup ctors ctI ps (types, id) sp ⟨hwc, lookup⟩)
  case refine_8 =>
    intro tvs ctors store vs types values ih tvs' ctors' store' hdisj hweakCT hweakS
    exact .tuple tvs' ctors' store' vs types (ih tvs' ctors' store' hdisj hweakCT hweakS)
  case refine_9 =>
    intro tvs ct st env tenv le nm bd t1 t2 ok lok z cons vals free bt ih tvs' ctI stI hd hwc hws
    have hle : tvs ≤ tvs' := by
      rcases hd with h | h
      all_goals omega
    have cons' := typeTenvCtor_weakening ct tenv.c env.c ctI ⟨hwc, cons⟩
    have vals' := ih ctI stI hwc hws
    have free' : checkFreevars tvs' [] t1 = true := checkFreevarsAdd tvs [] t1 free tvs' hle
    have envWeak : weakTenvE (.bindName nm 0 t1 (bindTvar tvs' le))
        (.bindName nm 0 t1 (bindTvar tvs le)) :=
      weakTenvE_bind (bindTvar tvs le) (bindTvar tvs' le) nm 0 t1
        (weakTenvE_bindTvar_le le tvs tvs' lok z hle)
    have bt' := typeE_weakening.1 tenv (.bindName nm 0 t1 (bindTvar tvs le))
      bd t2 tenv (.bindName nm 0 t1 (bindTvar tvs' le))
      ⟨bt, ⟨rfl, weakTenv_refl tenv ok.1⟩, envWeak⟩
    exact .closure tvs' ctI stI env tenv le nm bd t1 t2 ok lok z cons' vals' free' bt'
  case refine_10 =>
    intro tvs ct st ev funs nm ty tv le bs ok lok z cons vals tp lk nd m ih tvs' ctI stI hd hwc hws
    have hle : tvs ≤ tvs' := by
      rcases hd with h | h
      all_goals omega
    have cons' := typeTenvCtor_weakening ct tv.c ev.c ctI ⟨hwc, cons⟩
    have vals' := ih ctI stI hwc hws
    have envWeak : weakTenvE (bindVarList 0 bs (bindTvar tvs' le))
        (bindVarList 0 bs (bindTvar tvs le)) :=
      weakTenvE_bind_var_list bs _ _ 0 (weakTenvE_bindTvar_le le tvs tvs' lok z hle)
    have typed' := typeE_weakening.2.2 tv (bindVarList 0 bs (bindTvar tvs le))
      funs bs tv (bindVarList 0 bs (bindTvar tvs' le))
      ⟨tp, ⟨rfl, weakTenv_refl tv ok.1⟩, envWeak⟩
    exact .recclosure tvs' ctI stI ev funs nm ty tv le bs ok lok z cons' vals' typed' lk nd m
  case refine_11 =>
    intro tvs ctors store n t free lookup tvs' ctors' store' hdisj hweakCT hweakS
    exact .reference tvs' ctors' store' n t free (hweakS n (.refT t) lookup)
  case refine_12 =>
    intro tvs ctors store n lookup tvs' ctors' store' hdisj hweakCT hweakS
    exact .byteArray tvs' ctors' store' n (hweakS n .w8arrayT lookup)
  case refine_13 =>
    intro tvs ctors store n t free lookup tvs' ctors' store' hdisj hweakCT hweakS
    exact .array tvs' ctors' store' n t free (hweakS n (.varrayT t) lookup)
  case refine_14 =>
    intro tvs ctors store vs t free values ih tvs' ctors' store' hdisj hweakCT hweakS
    exact .vector tvs' ctors' store' vs t free
      (fun v hv => ih v hv tvs' ctors' store' hdisj hweakCT hweakS)
  case refine_15 =>
    intro tvs ctors store tvs' ctors' store' hdisj hweakCT hweakS
    exact .nil tvs' ctors' store'
  case refine_16 =>
    intro tvs ctors store v t vs ts head tail ihh iht tvs' ctors' store' hdisj hweakCT hweakS
    exact .cons tvs' ctors' store' v t vs ts (ihh tvs' ctors' store' hdisj hweakCT hweakS)
      (iht tvs' ctors' store' hdisj hweakCT hweakS)
  case refine_17 =>
    intro ct st vals tys fwd bwd fwdL fwdT fwdM bwdL bwdT bwdM ihf ihb ctI stI hc hs
    exact .related ctI stI vals tys fwd bwd fwdL
      (fun id v h => ihf id v h (fwd id v).1 ctI stI (Or.inr rfl) hc hs)
      fwdM bwdL
      (fun id entry h => ihb id entry h entry.1 ctI stI (Or.inr rfl) hc hs)
      bwdM

/-- Original `type_v_weakening` (`weakeningScript.sml:431`): value typing is
monotone in the constructor and store maps, provided the variable count is kept
or generalised from zero. HOL's inner binders `ctMap'` and `tenvS'` shadow the
outer specification maps, so Lean names the implementation maps `ctorsImpl` and
`storeImpl`, which is alpha-equivalent. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_v_weakening"
  (fmap_as_finite_support_parameters := [ctors, store, ctorsImpl, storeImpl])]
theorem typeV_weakening :
    ∀ (tvs : Nat)
      (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (store : HolFiniteMapExact Nat StoreT) (v : Value) (t : SemanticT),
      TypeV tvs ctors store v t →
      ∀ (tvs' : Nat)
        (ctorsImpl : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
        (storeImpl : HolFiniteMapExact Nat StoreT),
        (tvs = 0 ∨ tvs = tvs') ∧ weakCT ctorsImpl ctors ∧ weakS storeImpl store →
          TypeV tvs' ctorsImpl storeImpl v t := by
  intro tvs ctors store v t typed tvs' ctorsImpl storeImpl h
  exact typeV_weakening_lem tvs ctors store v t typed tvs' ctorsImpl storeImpl
    h.1 h.2.1 h.2.2

/-- Canonical-map codec witness for `type_v_weakening`'s specification ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_weakening_ctors
    (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctors) ctors.finiteSupport = ctors := by
  cases ctors
  rfl

/-- Canonical-map codec witness for `type_v_weakening`'s specification store map. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_weakening_store
    (store : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup store) store.finiteSupport = store := by
  cases store
  rfl

/-- Canonical-map codec witness for `type_v_weakening`'s implementation ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_weakening_ctorsImpl
    (ctorsImpl : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctorsImpl) ctorsImpl.finiteSupport =
      ctorsImpl := by
  cases ctorsImpl
  rfl

/-- Canonical-map codec witness for `type_v_weakening`'s implementation store map. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_weakening_storeImpl
    (storeImpl : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup storeImpl) storeImpl.finiteSupport =
      storeImpl := by
  cases storeImpl
  rfl

/-- Original `type_sv_weakening` (`weakeningScript.sml:549`): store-value typing is
monotone in the constructor and store-type maps. HOL splits on the store value and
the store type with `Cases_on`; Lean does the same over the reviewed `StoreValue`
and `StoreT` carriers, where the impossible HOL store types are absent. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_sv_weakening"
  (fmap_as_finite_support_parameters := [ctMap, tenvS, ctMapImpl, tenvSImpl])]
theorem typeSv_weakening
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (st : StoreT) (sv : StoreValue Value)
    (ctMapImpl : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvSImpl : HolFiniteMapExact Nat StoreT)
    (h : typeSv ctMap tenvS sv st ∧ weakCT ctMapImpl ctMap ∧ weakS tenvSImpl tenvS) :
    typeSv ctMapImpl tenvSImpl sv st := by
  obtain ⟨htyped, hweakCT, hweakS⟩ := h
  cases sv with
  | refv value =>
    cases st with
    | refT t =>
      exact typeV_weakening 0 ctMap tenvS value t htyped 0 ctMapImpl tenvSImpl
        ⟨Or.inl rfl, hweakCT, hweakS⟩
    | w8arrayT => exact htyped
    | varrayT t => exact htyped
  | w8array _ =>
    cases st with
    | refT t => exact htyped
    | w8arrayT => exact trivial
    | varrayT t => exact htyped
  | varray values =>
    cases st with
    | refT t => exact htyped
    | w8arrayT => exact htyped
    | varrayT t =>
      intro value hv
      exact typeV_weakening 0 ctMap tenvS value t (htyped value hv)
        0 ctMapImpl tenvSImpl ⟨Or.inl rfl, hweakCT, hweakS⟩
  | thunk _ _ => exact htyped

/-- Original `type_s_weakening` (`weakeningScript.sml:566`): the store typing is
monotone in the constructor map alone, because the store-type map is unchanged and
reflexive under `weakS`. HOL's binder names are swapped relative to `type_s_def`
(`tenvS` is the store and `st` the store-type map); Lean keeps the source order. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_s_weakening"
  (fmap_as_finite_support_parameters := [ctMap, st, ctMapImpl])]
theorem typeS_weakening
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : Store Value) (st : HolFiniteMapExact Nat StoreT)
    (ctMapImpl : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (h : typeS ctMap tenvS st ∧ weakCT ctMapImpl ctMap) :
    typeS ctMapImpl tenvS st := by
  obtain ⟨htyped, hweakCT⟩ := h
  unfold typeS at htyped ⊢
  intro loc
  obtain ⟨hdom, hsv⟩ := htyped loc
  refine ⟨hdom, ?_⟩
  intro t v hv
  exact typeSv_weakening ctMap st t v ctMapImpl st
    ⟨hsv t v hv, hweakCT, weakS_refl st⟩

/-- Original `type_all_env_weakening` (`weakeningScript.sml:525`): the whole-
environment typing relation is monotone in the constructor and store-type maps. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_all_env_weakening"
  (fmap_as_finite_support_parameters := [ctMap, tenvS, ctMapImpl, tenvSImpl])]
theorem typeAllEnv_weakening
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (tenv : TypeEnv) (env : SemEnv Value)
    (ctMapImpl : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvSImpl : HolFiniteMapExact Nat StoreT)
    (h : weakCT ctMapImpl ctMap ∧ weakS tenvSImpl tenvS ∧
      typeAllEnv ctMap tenvS env tenv) :
    typeAllEnv ctMapImpl tenvSImpl env tenv := by
  obtain ⟨hweakCT, hweakS, hall⟩ := h
  refine ⟨typeTenvCtor_weakening ctMap tenv.c env.c ctMapImpl ⟨hweakCT, hall.1⟩, ?_⟩
  refine nsAll2_mono _ _ ?_ env.v tenv.v hall.2
  intro id v w htv
  exact typeV_weakening w.1 ctMap tenvS v w.2 htv w.1 ctMapImpl tenvSImpl
    ⟨Or.inr rfl, hweakCT, hweakS⟩

/-- Canonical-map codec witness for `typeSv_weakening`'s specification ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeSv_weakening_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport =
      ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for `typeSv_weakening`'s specification store-type map. -/
theorem holFmapAsFiniteSupportParamWitness_typeSv_weakening_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport =
      tenvS := by
  cases tenvS
  rfl

/-- Canonical-map codec witness for `typeSv_weakening`'s implementation ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeSv_weakening_ctMapImpl
    (ctMapImpl : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapImpl) ctMapImpl.finiteSupport =
      ctMapImpl := by
  cases ctMapImpl
  rfl

/-- Canonical-map codec witness for `typeSv_weakening`'s implementation store-type map. -/
theorem holFmapAsFiniteSupportParamWitness_typeSv_weakening_tenvSImpl
    (tenvSImpl : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvSImpl) tenvSImpl.finiteSupport =
      tenvSImpl := by
  cases tenvSImpl
  rfl

/-- Canonical-map codec witness for `typeS_weakening`'s specification ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeS_weakening_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport =
      ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for `typeS_weakening`'s store-type map. -/
theorem holFmapAsFiniteSupportParamWitness_typeS_weakening_st
    (st : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup st) st.finiteSupport =
      st := by
  cases st
  rfl

/-- Canonical-map codec witness for `typeS_weakening`'s implementation ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeS_weakening_ctMapImpl
    (ctMapImpl : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapImpl) ctMapImpl.finiteSupport =
      ctMapImpl := by
  cases ctMapImpl
  rfl

/-- Canonical-map codec witness for `typeAllEnv_weakening`'s specification ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeAllEnv_weakening_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport =
      ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for `typeAllEnv_weakening`'s specification store-type map. -/
theorem holFmapAsFiniteSupportParamWitness_typeAllEnv_weakening_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport =
      tenvS := by
  cases tenvS
  rfl

/-- Canonical-map codec witness for `typeAllEnv_weakening`'s implementation ctor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeAllEnv_weakening_ctMapImpl
    (ctMapImpl : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMapImpl) ctMapImpl.finiteSupport =
      ctMapImpl := by
  cases ctMapImpl
  rfl

/-- Canonical-map codec witness for `typeAllEnv_weakening`'s implementation store-type map. -/
theorem holFmapAsFiniteSupportParamWitness_typeAllEnv_weakening_tenvSImpl
    (tenvSImpl : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvSImpl) tenvSImpl.finiteSupport =
      tenvSImpl := by
  cases tenvSImpl
  rfl

/-- Proof body for the tagged `type_d_weakening` theorem (Flapjack proof
    infrastructure, not a separate HOL declaration). -/
private theorem typeD_weakening_lem :
    (∀ (check : Bool) (tenv : TypeEnv) (d : AstHOL.Dec) (ids : TypeIds) (tenv' : TypeEnv),
        TypeD check tenv d ids tenv' →
        ∀ (tenv'' : TypeEnv), check = false → tenvOk tenv'' → weak tenv'' tenv →
          TypeD check tenv'' d ids tenv') ∧
    (∀ (check : Bool) (tenv : TypeEnv) (ds : List AstHOL.Dec) (ids : TypeIds)
        (tenv' : TypeEnv),
        TypeDs check tenv ds ids tenv' →
        ∀ (tenv'' : TypeEnv), check = false → tenvOk tenv'' → weak tenv'' tenv →
          TypeDs check tenv'' ds ids tenv') := by
  refine ⟨?_, ?_⟩
  all_goals
    intro check tenv d ids tenv' typed
    let P := fun (env : TypeEnv) (d : AstHOL.Dec) (ids : TypeIds) (env' : TypeEnv)
      (_ : TypeD check env d ids env') =>
      ∀ (tenv'' : TypeEnv), check = false → tenvOk tenv'' → weak tenv'' env →
        TypeD check tenv'' d ids env'
    let Ps := fun (env : TypeEnv) (ds : List AstHOL.Dec) (ids : TypeIds) (env' : TypeEnv)
      (_ : TypeDs check env ds ids env') =>
      ∀ (tenv'' : TypeEnv), check = false → tenvOk tenv'' → weak tenv'' env →
        TypeDs check tenv'' ds ids env'
    first
    | refine TypeD.rec (motive_1 := P) (motive_2 := Ps) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    | refine TypeDs.rec (motive_1 := P) (motive_2 := Ps) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    all_goals dsimp only [P, Ps] at *
    case refine_1 =>
      intro tvs env p e t bs loc value distinct pattern expression principal tenv'' hcheck hok hweak
      refine .value check tvs tenv'' p e t bs loc value distinct ?_ ?_ ?_
      · exact typeP_weakening.1 tvs env p t bs pattern tenv'' tvs
          ⟨Nat.le_refl tvs, hweak⟩
      · exact typeE_weakening.1 env (bindTvar tvs .empty) e t tenv'' (bindTvar tvs .empty)
          ⟨expression, hweak, weakTenvE_refl (bindTvar tvs .empty)⟩
      · intro h
        rw [hcheck] at h
        exact absurd h (by simp)
    case refine_2 =>
      intro env p e t bindings loc restricted distinct pattern expression tenv'' hcheck hok hweak
      refine .monomorphic check tenv'' p e t bindings loc ?_ distinct ?_ ?_
      · intro h
        rw [hcheck] at h
        exact absurd h (by simp)
      · exact typeP_weakening.1 0 env p t bindings pattern tenv'' 0
          ⟨Nat.le_refl 0, hweak⟩
      · exact typeE_weakening.1 env .empty e t tenv'' .empty
          ⟨expression, hweak, weakTenvE_refl .empty⟩
    case refine_3 =>
      intro env funs bindings tvs loc typed principal tenv'' hcheck hok hweak
      refine .recursive check tenv'' funs bindings tvs loc ?_ ?_
      · exact typeE_weakening.2.2 env (bindVarList 0 bindings (bindTvar tvs .empty)) funs
          bindings tenv'' (bindVarList 0 bindings (bindTvar tvs .empty))
          ⟨typed, hweak, weakTenvE_refl (bindVarList 0 bindings (bindTvar tvs .empty))⟩
      · intro h
        rw [hcheck] at h
        exact absurd h (by simp)
    case refine_4 =>
      intro env defs ids newTypes loc distinct fresh valid arity types tenv'' hcheck hok hweak
      rw [← hweak.1] at valid ⊢
      exact .datatype check tenv'' defs ids newTypes loc distinct fresh valid arity types
    case refine_5 =>
      intro env tvs name t loc free names distinct tenv'' hcheck hok hweak
      rw [← hweak.1] at names ⊢
      exact .abbreviation check tenv'' tvs name t loc free names distinct
    case refine_6 =>
      intro env name ts loc free names tenv'' hcheck hok hweak
      rw [← hweak.1] at names ⊢
      exact .exception check tenv'' name ts loc free names
    case refine_7 =>
      intro env name ds ids newEnv typed ih tenv'' hcheck hok hweak
      exact .module_ check tenv'' name ds ids newEnv (ih tenv'' hcheck hok hweak)
    case refine_8 =>
      intro env pd qd env₁ env₂ ids₁ ids₂ first second dj ihf ihs tenv'' hcheck hok hweak
      have first' := ihf tenv'' hcheck hok hweak
      have hokEnv₁ := typeDTenvOkHelper.2 check tenv'' pd ids₁ env₁ first' hok
      have hweakEnv := weak_extendDecTenv env₁ tenv'' env ⟨hokEnv₁, hweak⟩
      have hokEnv := extendDecTenvOk env₁ tenv'' ⟨hokEnv₁, hok⟩
      exact .local_ check tenv'' pd qd env₁ env₂ ids₁ ids₂ first'
        (ihs (extendDecTenv env₁ tenv'') hcheck hokEnv hweakEnv) dj
    case refine_9 =>
      intro env tenv'' hcheck hok hweak
      exact .nil check tenv''
    case refine_10 =>
      intro env d ds env₁ env₂ ids₁ ids₂ head tail disjoint ihh iht tenv'' hcheck hok hweak
      have head' := ihh tenv'' hcheck hok hweak
      have hokEnv₁ := typeDTenvOkHelper.1 check tenv'' d ids₁ env₁ head' hok
      have hweakEnv := weak_extendDecTenv env₁ tenv'' env ⟨hokEnv₁, hweak⟩
      have hokEnv := extendDecTenvOk env₁ tenv'' ⟨hokEnv₁, hok⟩
      exact .cons check tenv'' d ds env₁ env₂ ids₁ ids₂ head'
        (iht (extendDecTenv env₁ tenv'') hcheck hokEnv hweakEnv) disjoint

/-- Original `type_d_weakening` (`weakeningScript.sml:672`): declaration typing is
monotone in the constructor environment when the extra checks are switched off.
HOL's `ho_match_mp_tac type_d_ind` covers the mutual `type_d`/`type_ds` block;
Lean recurses over `TypeD`/`TypeDs` with one motive per family. The `check = F`
hypothesis makes the principal and restricted premises vacuous, and the nested
declaration environments are transported with `extendDecTenvOk`,
`weak_extendDecTenv` and `typeDTenvOkHelper`. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "type_d_weakening"]
theorem typeD_weakening :
    (∀ (check : Bool) (tenv : TypeEnv) (d : AstHOL.Dec) (ids : TypeIds) (tenv' : TypeEnv),
        TypeD check tenv d ids tenv' →
        ∀ (tenv'' : TypeEnv), (check = false ∧ tenvOk tenv'' ∧ weak tenv'' tenv) →
          TypeD check tenv'' d ids tenv') ∧
    (∀ (check : Bool) (tenv : TypeEnv) (ds : List AstHOL.Dec) (ids : TypeIds)
        (tenv' : TypeEnv),
        TypeDs check tenv ds ids tenv' →
        ∀ (tenv'' : TypeEnv), (check = false ∧ tenvOk tenv'' ∧ weak tenv'' tenv) →
          TypeDs check tenv'' ds ids tenv') := by
  constructor
  · intro check tenv d ids tenv' typed tenv'' h
    exact typeD_weakening_lem.1 check tenv d ids tenv' typed tenv'' h.1 h.2.1 h.2.2
  · intro check tenv ds ids tenv' typed tenv'' h
    exact typeD_weakening_lem.2 check tenv ds ids tenv' typed tenv'' h.1 h.2.1 h.2.2

/-- Original `weak_tenvE_bind_tvar2` (`weakeningScript.sml:113`, local): in a
closed, well-formed local environment, binding type variables on the
implementation side only needs the zero binding on the specification side. The
source's unused `n` and `t` binders are retained with independent type
variables `'a` and `'b` (Lean `{α β : Type}`). HOL's proof is 2 lines; this
port is 18 lines (about 9x) because it splits the zero and nonzero `tvs` bind
cases and rewrites both lookups explicitly. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weak_tenvE_bind_tvar2"]
theorem weakTenvE_bind_tvar2 {α β : Type} (tenv tenv' : TenvValExp) (_n : α) (tvs : Nat)
    (_t : β)
    (h : tenvValExpOk tenv ∧ numTvs tenv = 0 ∧ weakTenvE tenv' tenv) :
    weakTenvE (bindTvar tvs tenv') (bindTvar 0 tenv) := by
  obtain ⟨hok, hzero, hweak⟩ := h
  have hl0 : bindTvar 0 tenv = tenv := by simp [bindTvar]
  refine ⟨?_, ?_⟩
  · rw [hl0, hzero]
    exact Nat.zero_le _
  · intro n inc l t2
    rw [hl0]
    by_cases h0 : tvs = 0
    · subst h0
      have hl1 : bindTvar 0 tenv' = tenv' := by simp [bindTvar]
      rw [hl1]
      exact hweak.2 n inc l t2
    · have hl1 : bindTvar tvs tenv' = .bindTvar tvs tenv' := by simp [bindTvar, h0]
      rw [hl1]
      simp only [tveLookup]
      exact Iff.trans (tveLookup_no_tvs inc l tenv n t2 ⟨hok, hzero⟩)
        (Iff.trans (tveLookup_no_tvs (inc + tvs) l tenv n t2 ⟨hok, hzero⟩).symm
          (hweak.2 n (inc + tvs) l t2))

/-- Original `remove_lambda_prod` (`weakeningScript.sml:423`, local): the
tuple-destructuring lambda and its projection form are the same function. The
left side is written with the pattern lambda `fun ((x : α), (y : β)) => P x y`
as in HOL, and the three independent HOL type variables `'a`, `'b`, `'c` of `P`
become Lean `{α β γ : Type}`. Both sides are definitionally equal, so the proof
is `rfl`. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "remove_lambda_prod"]
theorem removeLambdaProd {α β γ : Type} (P : α → β → γ) :
    (fun ((x : α), (y : β)) => P x y) =
      fun xy => P (Prod.fst xy) (Prod.snd xy) := rfl

end Flapjack.TypeSysProps
