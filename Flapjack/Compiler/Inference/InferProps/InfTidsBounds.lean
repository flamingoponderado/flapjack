module

public import Flapjack.Compiler.Inference.InferProps
public import Flapjack.Compiler.Inference.Unify.Walk
public import Flapjack.Compiler.Inference.Unify.Walk.Term
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.Compiler.Inference.Unify.Walkstar.Induction

@[expose] public section

/-!
# Identifier-set bounds for inference substitutions

Counterparts of `inf_set_tids_infer_deBruijn_subst_SUBSET` and
`inf_set_tids_infer_type_subst_SUBSET`. HOL's `A ⊆ B` is the tagged
`infSetTidsSubset B A` (the pointwise `∀ id, infSetTids A id → B id`), and
`BIGUNION (IMAGE inf_set_tids (set l))` is the pointwise
`∃ s ∈ l, infSetTids s id`.
-/

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL Flapjack.Compiler.Inference.Infer
open Flapjack.Compiler.Inference.Unify

/-- A looked-up value occurs among the right components of the association
list. Flapjack infrastructure for the source-substitution bound. -/
private theorem mem_snd_of_lookup {α β : Type} [DecidableEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → v ∈ l.map Prod.snd
  | [], _, _, h => by simp [List.lookup] at h
  | (k', v') :: l, k, v, h => by
      simp only [List.lookup] at h
      split at h
      · simp_all
      · exact List.mem_cons_of_mem _ (mem_snd_of_lookup l k v h)

mutual
/-- Structural induction helper for the de Bruijn substitution bound. -/
private theorem dbSubstTidsType (subst : List InferT) (t : InferT) :
    ∀ id, infSetTids (inferDeBruijnSubst subst t) id →
      infSetTids t id ∨ ∃ s ∈ subst, infSetTids s id := by
  cases t with
  | varDb k =>
    intro id h
    cases hk : subst[k]? with
    | none => simp [inferDeBruijnSubst, hk, infSetTids] at h
    | some s =>
      refine Or.inr ⟨s, List.mem_iff_getElem?.mpr ⟨k, hk⟩, ?_⟩
      simpa [inferDeBruijnSubst, hk] using h
  | uvar k =>
    intro id h
    simp [inferDeBruijnSubst, infSetTids] at h
  | app ts name =>
    intro id h
    simp only [inferDeBruijnSubst, infSetTids] at h ⊢
    rcases h with same | nested
    · exact Or.inl (Or.inl same)
    · rcases dbSubstTidsList subst ts id nested with inTs | witness
      · exact Or.inl (Or.inr inTs)
      · exact Or.inr witness
termination_by sizeOf t

/-- List induction used by the de Bruijn substitution bound. -/
private theorem dbSubstTidsList (subst : List InferT) (ts : List InferT) :
    ∀ id, infSetTidsList (inferDeBruijnSubstList subst ts) id →
      infSetTidsList ts id ∨ ∃ s ∈ subst, infSetTids s id := by
  cases ts with
  | nil =>
    intro id h
    simp [inferDeBruijnSubstList, infSetTidsList] at h
  | cons t ts =>
    intro id h
    simp only [inferDeBruijnSubstList, infSetTidsList] at h ⊢
    rcases h with head | tail
    · rcases dbSubstTidsType subst t id head with inT | witness
      · exact Or.inl (Or.inl inT)
      · exact Or.inr witness
    · rcases dbSubstTidsList subst ts id tail with inTs | witness
      · exact Or.inl (Or.inr inTs)
      · exact Or.inr witness
termination_by sizeOf ts
end

/-- Original `inf_set_tids_infer_deBruijn_subst_SUBSET`: substituting de Bruijn
variables cannot introduce identifiers beyond the original type and the
substituted types. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "inf_set_tids_infer_deBruijn_subst_SUBSET"]
theorem infSetTidsInferDeBruijnSubstSubset (subst : List InferT) (t : InferT) :
    infSetTidsSubset (fun id => infSetTids t id ∨ ∃ s ∈ subst, infSetTids s id)
      (inferDeBruijnSubst subst t) :=
  dbSubstTidsType subst t

mutual
/-- Structural induction helper for the source-substitution bound. -/
private theorem typeSubstTidsType (subst : List (MlString × InferT)) (t : SemanticT) :
    ∀ id, infSetTids (inferTypeSubst subst t) id →
      setTids t id ∨ ∃ s ∈ subst.map Prod.snd, infSetTids s id := by
  cases t with
  | var name =>
    intro id h
    cases found : subst.lookup name with
    | none => simp [inferTypeSubst, found, infSetTids] at h
    | some s =>
      refine Or.inr ⟨s, mem_snd_of_lookup subst name s found, ?_⟩
      simpa [inferTypeSubst, found] using h
  | varDb n =>
    intro id h
    simp [inferTypeSubst, infSetTids] at h
  | app ts name =>
    intro id h
    simp only [inferTypeSubst, infSetTids, setTids] at h ⊢
    rcases h with same | nested
    · exact Or.inl (Or.inl same)
    · rcases typeSubstTidsList subst ts id nested with inTs | witness
      · exact Or.inl (Or.inr inTs)
      · exact Or.inr witness
termination_by sizeOf t

/-- List induction used by the source-substitution bound. -/
private theorem typeSubstTidsList (subst : List (MlString × InferT)) (ts : List SemanticT) :
    ∀ id, infSetTidsList (inferTypeSubstList subst ts) id →
      setTidsList ts id ∨ ∃ s ∈ subst.map Prod.snd, infSetTids s id := by
  cases ts with
  | nil =>
    intro id h
    simp [inferTypeSubstList, infSetTidsList] at h
  | cons t ts =>
    intro id h
    simp only [inferTypeSubstList, infSetTidsList, setTidsList] at h ⊢
    rcases h with head | tail
    · rcases typeSubstTidsType subst t id head with inT | witness
      · exact Or.inl (Or.inl inT)
      · exact Or.inr witness
    · rcases typeSubstTidsList subst ts id tail with inTs | witness
      · exact Or.inl (Or.inr inTs)
      · exact Or.inr witness
termination_by sizeOf ts
end

/-- Original `inf_set_tids_infer_type_subst_SUBSET`: substituting source type
variables cannot introduce identifiers beyond the original type and the
substituted types. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "inf_set_tids_infer_type_subst_SUBSET"]
theorem infSetTidsInferTypeSubstSubset (subst : List (MlString × InferT)) (t : SemanticT) :
    infSetTidsSubset
      (fun id => setTids t id ∨ ∃ s ∈ subst.map Prod.snd, infSetTids s id)
      (inferTypeSubst subst t) :=
  typeSubstTidsType subst t

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tVwalkSetTids_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Original `t_vwalk_set_tids` (`inferPropsScript.sml:3496`): walking a
    variable stays inside the substitution's identifier set. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_vwalk_set_tids"
  (fmap_as_finite_support_parameters := [s])]
theorem tVwalkSetTids (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) :
    ∀ v (tids : Nat → Prop),
      infSetTidsSubst tids s → infSetTidsSubset tids (tVwalk s v) := by
  intro v
  refine tVwalkInd s hw
    (fun v => ∀ tids, infSetTidsSubst tids s → infSetTidsSubset tids (tVwalk s v)) ?_ v
  intro v ih tids hsub
  rw [tVwalkEq s hw v]
  cases hl : s.lookup v with
  | none =>
    simp [infSetTidsSubset, infSetTids]
  | some t =>
    cases t with
    | uvar u =>
      exact ih (.uvar u) u ⟨hl, rfl⟩ tids hsub
    | varDb n =>
      simp [infSetTidsSubset, infSetTids]
    | app ts tc =>
      exact hsub (.app ts tc) ⟨v, hl⟩

/-- A member of a list contributes its identifiers to the list's union. -/
private theorem infSetTidsListOfMem (t : InferT) (ts : List InferT) (id : Nat)
    (hmem : t ∈ ts) (hid : infSetTids t id) : infSetTidsList ts id := by
  induction ts with
  | nil =>
    simp at hmem
  | cons s ss ih =>
    simp only [List.mem_cons] at hmem
    simp only [infSetTidsList]
    rcases hmem with rfl | hmem
    · exact Or.inl hid
    · exact Or.inr (ih hmem)

/-- Every identifier of a list whose members lie inside `tids` lies inside it. -/
private theorem infSetTidsListSubset (tids : Nat → Prop) (ts : List InferT) :
    (∀ a ∈ ts, infSetTidsSubset tids a) → ∀ id, infSetTidsList ts id → tids id := by
  induction ts with
  | nil =>
    intro _ id hid
    simp [infSetTidsList] at hid
  | cons t ts ih =>
    intro h id hid
    simp only [infSetTidsList] at hid
    rcases hid with hid | hid
    · exact h t (by simp) id hid
    · exact ih (fun a ha => h a (by simp [ha])) id hid

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkSetTids_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Original `t_walk_set_tids` (`inferPropsScript.sml:3512`): a walked type
    stays inside the substitution's identifier set. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_walk_set_tids"
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkSetTids (s : HolFiniteMapExact Nat InferT) (t t' : InferT)
    (tids : Nat → Prop) :
    (h : tWfs s ∧ infSetTidsSubst tids s ∧ infSetTidsSubset tids t ∧
      tWalk s t = t') →
      infSetTidsSubset tids t' := by
  intro h
  obtain ⟨hw, hsub, hts, hwalk⟩ := h
  cases t with
  | varDb n =>
    rw [tWalkEqn.2.2] at hwalk
    subst hwalk
    exact hts
  | app ts tc =>
    rw [tWalkEqn.2.1] at hwalk
    subst hwalk
    exact hts
  | uvar v =>
    rw [tWalkEqn.1] at hwalk
    subst hwalk
    exact tVwalkSetTids s hw v tids hsub

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkstarSetTids_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Original `t_walkstar_set_tids` (`inferPropsScript.sml:3526`): a normalised
    type stays inside the substitution's identifier set. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_walkstar_set_tids"
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarSetTids (s : HolFiniteMapExact Nat InferT) (t t' : InferT)
    (tids : Nat → Prop) :
    (h : tWfs s ∧ infSetTidsSubst tids s ∧ infSetTidsSubset tids t ∧
      tWalkstar s t = t') →
      infSetTidsSubset tids t' := by
  intro h
  obtain ⟨hw, hsub, hts, hwalk⟩ := h
  have key : ∀ t, ∀ tids t', infSetTidsSubst tids s → infSetTidsSubset tids t →
      tWalkstar s t = t' → infSetTidsSubset tids t' := by
    apply tWalkstarInd s hw
    intro t ih tids t' hsub hts hwalk
    cases t with
    | varDb m =>
      simp only [walkstarEqn s hw, tWalkEqn.2.2] at hwalk
      rw [← hwalk]
      simp [infSetTidsSubset, infSetTids]
    | uvar v =>
      simp only [walkstarEqn s hw, tWalkEqn.1] at hwalk
      cases hv : tVwalk s v with
      | varDb k =>
        simp only [hv] at hwalk
        rw [← hwalk]
        simp [infSetTidsSubset, infSetTids]
      | uvar u =>
        simp only [hv] at hwalk
        rw [← hwalk]
        simp [infSetTidsSubset, infSetTids]
      | app =>
        rename_i ts idx
        simp only [hv] at hwalk
        rw [← hwalk]
        have hwalk' : tWalk s (.uvar v) = .app ts idx := Eq.trans (tWalkEqn.1 s v) hv
        have hsub' : infSetTidsSubset tids (.app ts idx) :=
          tWalkSetTids s (.uvar v) (.app ts idx) tids ⟨hw, hsub, hts, hwalk'⟩
        intro id hid
        simp only [infSetTids] at hid
        rcases hid with rfl | hid
        · exact hsub' id (by simp [infSetTids])
        · refine infSetTidsListSubset tids (ts.map (tWalkstar s)) ?_ id hid
          intro a ha
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact ih ts idx b ⟨hwalk', hb⟩ tids (tWalkstar s b) hsub
            (fun i hi => hsub' i (by
              simp only [infSetTids]
              exact Or.inr (infSetTidsListOfMem b ts i hb hi))) rfl
    | app =>
      rename_i ts idx
      simp only [walkstarEqn s hw, tWalkEqn.2.1] at hwalk
      rw [← hwalk]
      intro id hid
      simp only [infSetTids] at hid
      rcases hid with rfl | hid
      · exact hts id (by simp [infSetTids])
      · refine infSetTidsListSubset tids (ts.map (tWalkstar s)) ?_ id hid
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact ih ts idx b ⟨tWalkEqn.2.1 s ts idx, hb⟩ tids (tWalkstar s b) hsub
          (fun i hi => hts i (by
            simp only [infSetTids]
            exact Or.inr (infSetTidsListOfMem b ts i hb hi))) rfl
  exact key t tids t' hsub hts hwalk

end Flapjack.Compiler.Inference.InferProps
