module

public import Flapjack.Compiler.Inference.Unify.Encoding
public import Flapjack.HOL.Unification.Subst.Vars
public import Flapjack.FiniteMap.BroadCodec

@[expose] public section

/-! Inference-substitution range variables used by the inference proofs. -/
namespace Flapjack.Compiler.Inference.Unify
open Flapjack.HOL.Unification

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_tRangeVars_s {κ : Type}
    (s : HolFiniteMapExact κ InferT) (key : κ) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `t_rangevars_def`: range variables after encoding all stored types. -/
@[hol "cakeml/compiler/inference/unifyScript.sml" "t_rangevars_def"
  (fmap_as_finite_support_parameters := [s])]
noncomputable def tRangeVars {κ : Type} (s : HolFiniteMapExact κ InferT) : Set Nat :=
  rangeVars (s.map2 (fun p => encodeInferT p.2))

/-- The canonical inference substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_finiteTRangeVars_t {κ : Type}
    (t : HolFiniteMapExact κ InferT) (key : κ) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad t)).lookup key = t.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad t)).finiteSupport = t.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad t) = t := by
  cases t
  exact ⟨rfl, rfl, rfl⟩

/-- Original `finite_t_rangevars`: the encoded range variables of a
substitution form a finite set. -/
@[hol "cakeml/compiler/inference/unifyScript.sml" "finite_t_rangevars"
  (fmap_as_finite_support_parameters := [t])]
theorem finiteTRangeVars {κ : Type} (t : HolFiniteMapExact κ InferT) :
    Set.Finite (tRangeVars t) := by
  simpa only [tRangeVars] using finiteRangeVars (t.map2 (fun p => encodeInferT p.2))

end Flapjack.Compiler.Inference.Unify
