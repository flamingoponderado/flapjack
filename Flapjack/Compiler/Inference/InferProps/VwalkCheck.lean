module

public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.Unify.Walk
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.Compiler.Inference.Unify.Walkstar.Induction
public import Flapjack.Compiler.Inference.Unify.Walk.ToVar

@[expose] public section

/-! The substitution check survives walking a variable. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.Compiler.Inference.Infer
open Flapjack.Compiler.Inference.Unify

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tVwalkCheck_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- HOL's unused `t : α` binder is vacuous: it occurs nowhere in the
    conclusion, so it is retained as `_t` to keep the quantifier shape. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_vwalk_check"
  (fmap_as_finite_support_parameters := [s])]
theorem tVwalkCheck {α : Type} (s : HolFiniteMapExact Nat InferT) (h : tWfs s) :
    ∀ (n tvs : Nat) (uvs : Nat → Prop) (_t : α),
      uvs n ∧ checkS tvs uvs s → checkT tvs uvs (tVwalk s n) := by
  intro n
  refine tVwalkInd s h
    (fun v => ∀ (tvs : Nat) (uvs : Nat → Prop) (_t : α),
      uvs v ∧ checkS tvs uvs s → checkT tvs uvs (tVwalk s v)) ?_ n
  intro v ih tvs uvs _t hpre
  obtain ⟨hn, hcs⟩ := hpre
  rw [tVwalkEq s h v]
  cases found : s.lookup v with
  | none =>
    simp only [checkT_uvar]
    exact hn
  | some x =>
    cases x with
    | uvar u =>
      have hu : uvs u := by
        have hv := hcs v (by simp [found])
        rw [found, Option.getD_some] at hv
        simpa [checkT] using hv
      exact ih (.uvar u) u ⟨found, rfl⟩ tvs uvs _t ⟨hu, hcs⟩
    | varDb m =>
      have hv := hcs v (by simp [found])
      rw [found, Option.getD_some] at hv
      exact hv
    | app ts tc =>
      have hv := hcs v (by simp [found])
      rw [found, Option.getD_some] at hv
      exact hv

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkstarNoVars_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

mutual
/-- Type case of the identity law for substitutions that check against no
    unification variables. -/
private theorem tWalkstarNoVarsType (tvs : Nat) (uvs : Nat → Prop)
    (s : HolFiniteMapExact Nat InferT) (t : InferT) (hw : tWfs s)
    (huvs : uvs = (fun _ => False)) (h : checkT tvs uvs t) :
    tWalkstar s t = t := by
  cases t with
  | varDb n =>
    rw [walkstarEqn s hw, tWalkEqn.2.2]
  | uvar v =>
    simp [huvs] at h
  | app ts tc =>
    have hl := (checkT_app tvs tc uvs ts).mp h
    rw [walkstarEqn s hw, tWalkEqn.2.1]
    simp only [tWalkstarNoVarsList tvs uvs s ts hw huvs hl]
termination_by sizeOf t

/-- List case of the same identity law. -/
private theorem tWalkstarNoVarsList (tvs : Nat) (uvs : Nat → Prop)
    (s : HolFiniteMapExact Nat InferT) (ts : List InferT) (hw : tWfs s)
    (huvs : uvs = (fun _ => False)) (h : checkTList tvs uvs ts) :
    ts.map (tWalkstar s) = ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    have h' := (checkTList_cons tvs uvs t ts).mp h
    rw [List.map_cons, tWalkstarNoVarsType tvs uvs s t hw huvs h'.1,
      tWalkstarNoVarsList tvs uvs s ts hw huvs h'.2]
termination_by sizeOf ts
end

/-- The general form of HOL's local `t_walkstar_no_vars`
    (`inferPropsScript.sml:1356`): a type that checks against no unification
    variables is unchanged by normalisation. The public theorem below
    instantiates the uvar set, as HOL's exported copy does. -/
private theorem tWalkstarNoVarsUvars (tvs : Nat) (uvs : Nat → Prop) (t : InferT)
    (s : HolFiniteMapExact Nat InferT) :
    tWfs s → uvs = (fun _ => False) → checkT tvs uvs t → tWalkstar s t = t := by
  intro hw huvs h
  exact tWalkstarNoVarsType tvs uvs s t hw huvs h

/-- Original `t_walkstar_no_vars` (`inferPropsScript.sml:1372`): a type that
    checks against no unification variables is unchanged by normalisation. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_walkstar_no_vars" 1372
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarNoVars (tvs : Nat) (t : InferT) (s : HolFiniteMapExact Nat InferT) :
    (h : tWfs s ∧ checkT tvs (fun _ => False) t) → tWalkstar s t = t := by
  intro h
  obtain ⟨hw, h⟩ := h
  exact tWalkstarNoVarsUvars tvs (fun _ => False) t s hw rfl h

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkstarCheck_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Every element of a checked list is itself checked. -/
private theorem checkTListMem (n : Nat) (uvars : Nat → Prop) (ts : List InferT) :
    checkTList n uvars ts → ∀ a ∈ ts, checkT n uvars a := by
  induction ts with
  | nil =>
    intro _ a ha
    cases ha
  | cons t ts ih =>
    intro h a ha
    rw [checkTList_cons] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact ih h.2 a ha

/-- A list of normalised types is checked when each of its elements is. -/
private theorem tWalkstarCheckList (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (uvs : Nat → Prop) (ts : List InferT) :
    (∀ a ∈ ts, checkT tvs uvs (tWalkstar s a)) →
      checkTList tvs uvs (ts.map (tWalkstar s)) := by
  induction ts with
  | nil =>
    intro _
    exact (checkTList_nil tvs uvs).mpr trivial
  | cons t ts ih =>
    intro h
    rw [List.map_cons, checkTList_cons]
    exact ⟨h t (by simp), ih (fun a ha => h a (by simp [ha]))⟩

/-- The general form of HOL's local `t_walkstar_check'`
    (`inferPropsScript.sml:1203`): normalising a checked type keeps it checked
    against the smaller uvar set once the substitution's domain is dropped. -/
private theorem tWalkstarCheckType (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) :
    ∀ t tvs uvs, checkS tvs (fun v => uvs v ∨ v ∈ s.domain) s →
      checkT tvs (fun v => uvs v ∨ v ∈ s.domain) t →
      checkT tvs uvs (tWalkstar s t) := by
  apply tWalkstarInd s hw
  intro t ih tvs uvs hs ht
  cases t with
  | varDb m =>
    rw [checkT_varDb] at ht
    simp only [walkstarEqn s hw, tWalkEqn.2.2, checkT_varDb]
    exact ht
  | uvar n =>
    have hvn : uvs n ∨ n ∈ s.domain := (checkT_uvar tvs n _).mp ht
    have hvc : checkT tvs (fun v => uvs v ∨ v ∈ s.domain) (tVwalk s n) :=
      tVwalkCheck s hw n tvs (fun v => uvs v ∨ v ∈ s.domain) () ⟨hvn, hs⟩
    cases hv : tVwalk s n with
    | varDb k =>
      simp only [walkstarEqn s hw, tWalkEqn.1, hv, checkT_varDb] at hvc ⊢
      exact hvc
    | uvar u =>
      simp only [walkstarEqn s hw, tWalkEqn.1, hv, checkT_uvar] at hvc ⊢
      rcases hvc with hu | hu
      · exact hu
      · exact absurd hu (tVwalkToVar s hw n u hv)
    | app ts tc =>
      simp only [walkstarEqn s hw, tWalkEqn.1, hv, checkT_app] at hvc ⊢
      exact tWalkstarCheckList s tvs uvs ts
        (fun a ha => ih ts tc a ⟨Eq.trans (tWalkEqn.1 s n) hv, ha⟩ tvs uvs hs
          (checkTListMem tvs _ ts hvc a ha))
  | app ts tc =>
    rw [checkT_app] at ht
    have hlist : checkTList tvs (fun v => uvs v ∨ v ∈ s.domain) ts := ht
    simp only [walkstarEqn s hw, tWalkEqn.2.1, checkT_app]
    exact tWalkstarCheckList s tvs uvs ts
      (fun a ha => ih ts tc a ⟨tWalkEqn.2.1 s ts tc, ha⟩ tvs uvs hs
        (checkTListMem tvs _ ts hlist a ha))

/-- Original `t_walkstar_check` (`inferPropsScript.sml:1242`): normalising a
    checked type keeps it checked against the smaller uvar set once the
    substitution's domain is dropped. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_walkstar_check" 1242
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarCheck (s : HolFiniteMapExact Nat InferT) (t : InferT)
    (tvs : Nat) (uvs : Nat → Prop) :
    (h : tWfs s ∧ checkS tvs (fun v => uvs v ∨ v ∈ s.domain) s ∧
      checkT tvs (fun v => uvs v ∨ v ∈ s.domain) t) →
      checkT tvs uvs (tWalkstar s t) := by
  intro h
  obtain ⟨hw, hs, ht⟩ := h
  exact tWalkstarCheckType s hw t tvs uvs hs ht

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkstarCheckPrime_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Original local `t_walkstar_check'` (`inferPropsScript.sml:1203`): the
general form of checked-type preservation under normalisation. The model's
normalizer equals HOL's definition for well-formed substitutions only. Outside
t_wfs HOL leaves t_walkstar unspecified and Lean makes a choice. This theorem
carries the tWfs s premise. Length note: HOL is 38 lines from the Theorem line
through QED (1203-1240), Lean is 8 lines using the existing private
tWalkstarCheckType helper (about 0.2x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_walkstar_check'" 1203
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarCheckPrime (s : HolFiniteMapExact Nat InferT)
    (hw : tWfs s) :
    ∀ (t : InferT) (tvs : Nat) (uvs : Nat → Prop),
      (checkS tvs (fun v => uvs v ∨ v ∈ s.domain) s ∧
        checkT tvs (fun v => uvs v ∨ v ∈ s.domain) t) →
      checkT tvs uvs (tWalkstar s t) := by
  intro t tvs uvs h
  exact tWalkstarCheckType s hw t tvs uvs h.1 h.2

/-- A walk that stops at a de Bruijn index came from a bound variable. -/
private theorem tVwalkVarDbDom (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (n k : Nat) (hv : tVwalk s n = .varDb k) : n ∈ s.domain := by
  cases hl : s.lookup n with
  | none =>
    rw [tVwalkEq s hw n, hl] at hv
    exact absurd hv (by simp)
  | some t =>
    change s.lookup n ≠ none
    simp [hl]

/-- A walk that stops at an application came from a bound variable. -/
private theorem tVwalkAppDom (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (n : Nat) (ts : List InferT) (tc : Nat) (hv : tVwalk s n = .app ts tc) :
    n ∈ s.domain := by
  cases hl : s.lookup n with
  | none =>
    rw [tVwalkEq s hw n, hl] at hv
    exact absurd hv (by simp)
  | some t =>
    change s.lookup n ≠ none
    simp [hl]

/-- A walk that stops at a variable other than its start came from a bound
    variable. -/
private theorem tVwalkUvarDom (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (n u : Nat) (hv : tVwalk s n = .uvar u) (hne : u ≠ n) : n ∈ s.domain := by
  cases hl : s.lookup n with
  | none =>
    rw [tVwalkEq s hw n, hl] at hv
    exact absurd (InferT.uvar.inj hv) (Ne.symm hne)
  | some t =>
    change s.lookup n ≠ none
    simp [hl]

/-- A checked map is checked elementwise. -/
private theorem checkTListMapMem (n : Nat) (uvars : Nat → Prop) (ts : List InferT)
    (f : InferT → InferT) :
    checkTList n uvars (ts.map f) → ∀ a ∈ ts, checkT n uvars (f a) := by
  induction ts with
  | nil =>
    intro _ a ha
    cases ha
  | cons t ts ih =>
    intro h a ha
    rw [List.map_cons, checkTList_cons] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact ih h.2 a ha

/-- A list whose elements are all checked is itself checked. -/
private theorem tWalkstarUncheckList (s : HolFiniteMapExact Nat InferT)
    (maxTvs : Nat) (uvs : Nat → Prop) (ts : List InferT) :
    (∀ a ∈ ts, checkT maxTvs (fun v => uvs v ∨ v ∈ s.domain) a) →
      checkTList maxTvs (fun v => uvs v ∨ v ∈ s.domain) ts := by
  induction ts with
  | nil =>
    intro _
    exact (checkTList_nil maxTvs _).mpr trivial
  | cons t ts ih =>
    intro h
    rw [checkTList_cons]
    exact ⟨h t (by simp), ih (fun a ha => h a (by simp [ha]))⟩

/-- The general form of HOL's local `t_walkstar_uncheck_lem`
    (`inferPropsScript.sml:1253`): a normalised type that checks against `uvs`
    came from a type that checks against `uvs` extended by the substitution's
    domain. -/
private theorem tWalkstarUncheckType (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) :
    ∀ t maxTvs uvs, checkT maxTvs uvs (tWalkstar s t) →
      checkT maxTvs (fun v => uvs v ∨ v ∈ s.domain) t := by
  apply tWalkstarInd s hw
  intro t ih maxTvs uvs ht
  cases t with
  | varDb m =>
    simp only [walkstarEqn s hw, tWalkEqn.2.2, checkT_varDb] at ht
    simp only [checkT_varDb]
    exact ht
  | uvar n =>
    simp only [walkstarEqn s hw, tWalkEqn.1] at ht
    cases hv : tVwalk s n with
    | varDb k =>
      simp only [hv, checkT_varDb] at ht
      rw [checkT_uvar]
      exact Or.inr (tVwalkVarDbDom s hw n k hv)
    | app ts tc =>
      simp only [hv, checkT_app] at ht
      rw [checkT_uvar]
      exact Or.inr (tVwalkAppDom s hw n ts tc hv)
    | uvar u =>
      simp only [hv, checkT_uvar] at ht
      rw [checkT_uvar]
      by_cases hune : u = n
      · exact Or.inl (hune ▸ ht)
      · exact Or.inr (tVwalkUvarDom s hw n u hv hune)
  | app ts tc =>
    simp only [walkstarEqn s hw, tWalkEqn.2.1, checkT_app] at ht
    simp only [checkT_app]
    exact tWalkstarUncheckList s maxTvs uvs ts
      (fun a ha => ih ts tc a ⟨tWalkEqn.2.1 s ts tc, ha⟩ maxTvs uvs
        (checkTListMapMem maxTvs uvs ts (tWalkstar s) ht a ha))

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkstarUncheck_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Original `t_walkstar_uncheck` (`inferPropsScript.sml:1276`): a normalised
    type that checks against `uvs` came from a type that checks against `uvs`
    extended by the substitution's domain. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_walkstar_uncheck" 1276
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarUncheck (s : HolFiniteMapExact Nat InferT) (t : InferT)
    (maxTvs : Nat) (uvs : Nat → Prop) :
    (h : checkT maxTvs uvs (tWalkstar s t) ∧ tWfs s) →
      checkT maxTvs (fun v => uvs v ∨ v ∈ s.domain) t := by
  intro h
  obtain ⟨ht, hw⟩ := h
  exact tWalkstarUncheckType s hw t maxTvs uvs ht

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkstarUncheckLemma_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Original local `t_walkstar_uncheck_lem` (`inferPropsScript.sml:1253`): the
general form recovering a checked type from its normalisation. The model's
normalizer equals HOL's definition for well-formed substitutions only. Outside
t_wfs HOL leaves t_walkstar unspecified and Lean makes a choice. This theorem
carries the tWfs s premise. Length note: HOL is 22 lines from the Theorem line
through QED (1253-1274), Lean is 7 lines using the existing private
tWalkstarUncheckType helper (about 0.3x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "t_walkstar_uncheck_lem" 1253
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarUncheckLemma (s : HolFiniteMapExact Nat InferT)
    (hw : tWfs s) :
    ∀ (t : InferT) (maxTvs : Nat) (uvs : Nat → Prop),
      checkT maxTvs uvs (tWalkstar s t) →
      checkT maxTvs (fun v => uvs v ∨ v ∈ s.domain) t := by
  intro t maxTvs uvs ht
  exact tWalkstarUncheckType s hw t maxTvs uvs ht

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_checkTWalkstar_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

mutual
/-- Type case of the empty-set check for normalised types. -/
private theorem checkTWalkstarType (t : InferT) (tvs : Nat)
    (s : HolFiniteMapExact Nat InferT) :
    tWfs s → checkT tvs (fun k => k ∈ s.domain) t →
      (∀ uv, uv ∈ s.domain → checkT tvs (fun _ => False) (tWalkstar s (.uvar uv))) →
      checkT tvs (fun _ => False) (tWalkstar s t) := by
  cases t with
  | varDb m =>
    intro hw h _
    simp only [walkstarEqn s hw, tWalkEqn.2.2, checkT_varDb] at h ⊢
    exact h
  | uvar v =>
    intro _ h hv
    rw [checkT_uvar] at h
    exact hv v h
  | app ts tc =>
    intro hw h hv
    simp only [walkstarEqn s hw, tWalkEqn.2.1, checkT_app] at h ⊢
    exact checkTWalkstarList ts tvs s hw h hv
termination_by sizeOf t

/-- List case of the empty-set check for normalised types. -/
private theorem checkTWalkstarList (ts : List InferT) (tvs : Nat)
    (s : HolFiniteMapExact Nat InferT) :
    tWfs s → checkTList tvs (fun k => k ∈ s.domain) ts →
      (∀ uv, uv ∈ s.domain → checkT tvs (fun _ => False) (tWalkstar s (.uvar uv))) →
      checkTList tvs (fun _ => False) (ts.map (tWalkstar s)) := by
  cases ts with
  | nil =>
    intro _ _ _
    exact (checkTList_nil tvs _).mpr trivial
  | cons t ts =>
    intro hw h hv
    rw [checkTList_cons] at h
    rw [List.map_cons, checkTList_cons]
    exact ⟨checkTWalkstarType t tvs s hw h.1 hv,
      checkTWalkstarList ts tvs s hw h.2 hv⟩
termination_by sizeOf ts
end

/-- Original `check_t_walkstar` (`inferPropsScript.sml:1337`): normalising a
    type checked against the substitution's domain yields one checked against
    no unification variables, given the domain's own normalisations check. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_t_walkstar"
  (fmap_as_finite_support_parameters := [s])]
theorem checkTWalkstar :
    (∀ (t : InferT) (tvs : Nat) (s : HolFiniteMapExact Nat InferT),
      tWfs s ∧ checkT tvs (fun k => k ∈ s.domain) t ∧
        (∀ uv, uv ∈ s.domain →
          checkT tvs (fun _ => False) (tWalkstar s (.uvar uv))) →
        checkT tvs (fun _ => False) (tWalkstar s t)) ∧
    (∀ (ts : List InferT) (tvs : Nat) (s : HolFiniteMapExact Nat InferT),
      tWfs s ∧ checkTList tvs (fun k => k ∈ s.domain) ts ∧
        (∀ uv, uv ∈ s.domain →
          checkT tvs (fun _ => False) (tWalkstar s (.uvar uv))) →
        checkTList tvs (fun _ => False) (ts.map (tWalkstar s))) := by
  constructor
  · intro t tvs s h
    exact checkTWalkstarType t tvs s h.1 h.2.1 h.2.2
  · intro ts tvs s h
    exact checkTWalkstarList ts tvs s h.1 h.2.1 h.2.2

end Flapjack.Compiler.Inference.InferProps
