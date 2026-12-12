module

public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.Unify.Walk
public import Flapjack.Compiler.Inference.Unify.Walkstar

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
    tWfs s → checkT tvs (fun _ => False) t → tWalkstar s t = t := by
  intro hw h
  exact tWalkstarNoVarsUvars tvs (fun _ => False) t s hw rfl h

end Flapjack.Compiler.Inference.InferProps
