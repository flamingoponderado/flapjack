module

public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.Unify.Walk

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

end Flapjack.Compiler.Inference.InferProps
