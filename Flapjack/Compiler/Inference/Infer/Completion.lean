module

public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.Unify.Unification
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.FiniteMap.BroadCodec

@[expose] public section

/-! Source constraint-completion relations on inference substitutions. -/
namespace Flapjack.Compiler.Inference.Infer.Completion
open Flapjack.Compiler.Inference.Unify Flapjack.Compiler.Inference.Infer

/-- The inference substitution survives the broad-map codec roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_pureAddConstraints_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

/-- The inference substitution survives the broad-map codec roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_pureAddConstraints_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `pure_add_constraints_def`: adding a list of constraints only
threads the selected unifier through the finite-map substitution.
Clause by clause this is HOL's definition. It equals HOL's for well-formed
substitutions only: outside `t_wfs` HOL leaves `t_unify`/`t_walkstar`
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "pure_add_constraints_def"
  (fmap_as_finite_support_parameters := [s1, s2]) (equal_on_wfs_substitutions)]
noncomputable def pureAddConstraints (s1 : HolFiniteMapExact Nat InferT)
    (extra : List (InferT × InferT)) (s2 : HolFiniteMapExact Nat InferT) : Prop :=
  match extra with
  | [] => s1 = s2
  | (t1, t2) :: rest => ∃ mid : HolFiniteMapExact Nat InferT,
      tUnifyModel s1 t1 t2 = some mid ∧ pureAddConstraints mid rest s2

/-- The inference substitution survives the broad-map codec roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletion_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

/-- The inference substitution survives the broad-map codec roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletion_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `sub_completion_def`: a substitution completes constraints over
the first `next_uvar` variables, and every mapped variable normalizes to a
checked type without remaining unification variables.
Clause by clause this is HOL's definition. It equals HOL's for well-formed
substitutions only: outside `t_wfs` HOL leaves `t_unify`/`t_walkstar`
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "sub_completion_def"
  (fmap_as_finite_support_parameters := [s1, s2]) (equal_on_wfs_substitutions)]
noncomputable def subCompletion (tvs : Nat) (nextUvar : Nat)
    (s1 : HolFiniteMapExact Nat InferT) (extra : List (InferT × InferT))
    (s2 : HolFiniteMapExact Nat InferT) : Prop :=
  pureAddConstraints s1 extra s2 ∧
    (∀ k, k < nextUvar → s2.lookup k ≠ none) ∧
    (∀ uv, s2.lookup uv ≠ none →
      checkT tvs (fun _ => False) (tWalkstar s2 (.uvar uv)))

end Flapjack.Compiler.Inference.Infer.Completion
