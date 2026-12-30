module

public import Flapjack.Compiler.Inference.Unify.EncodingInvariant
public import Flapjack.Compiler.Inference.Unify.Walkstar.Submap
public import Flapjack.HOL.Unification.UnifProps.Soundness

@[expose] public section

/-! Soundness of inference-type unification through the first-order model. -/
namespace Flapjack.Compiler.Inference.Unify
open Flapjack.HOL.Unification

/-- Canonical map roundtrip for the input substitution of `t_unify_unifier`. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyModelSound_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Canonical map roundtrip for the result substitution of `t_unify_unifier`. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyModelSound_sx
    (sx : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).lookup key = sx.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).finiteSupport = sx.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx) = sx :=
  holFmapAsFiniteSupportParamWitness_tVR_subst sx key

/-- Exact HOL `t_unify_unifier` (`unifyScript.sml:2659-2707`): a successful
model unification result is well formed, extends the input substitution and
normalizes both input types equally. The canonical map carriers cover the
input and result substitutions; the selected first-order unifier is only
identified with HOL under `tWfs`. -/
@[hol "cakeml/compiler/inference/unifyScript.sml" "t_unify_unifier"
  (fmap_as_finite_support_parameters := [s, sx])]
theorem tUnifyModelSound (s : HolFiniteMapExact Nat InferT) (t1 t2 : InferT)
    (sx : HolFiniteMapExact Nat InferT) (h : tWfs s ∧ tUnifyModel s t1 t2 = some sx) :
    tWfs sx ∧ s.submap sx ∧ tWalkstar sx t1 = tWalkstar sx t2 := by
  have aux := encodeUnifyModelAll 0 (encodeSubst s) (encodeInferT t1) (encodeInferT t2)
    s t1 t2 ⟨rfl, Or.inl ⟨rfl, rfl⟩, h.1⟩
  rw [h.2] at aux
  simp only [Option.map_some] at aux
  have sound := tunifyAuxSound _ _ _ _ ⟨h.1, aux⟩
  refine ⟨sound.1, ?_, ?_⟩
  · intro k v found
    have encoded : (encodeSubst s).lookup k = some (encodeInferT v) := by
      simp [encodeSubst, HolFiniteMapExact.lookup_map2, found]
    have mapped := sound.2.1 k (encodeInferT v) encoded
    cases target : sx.lookup k with
    | none => simp [encodeSubst, HolFiniteMapExact.lookup_map2, target] at mapped
    | some value =>
      simp only [encodeSubst, HolFiniteMapExact.lookup_map2, target, Option.map_some,
        Option.some.injEq] at mapped
      have same := congrArg decodeInferT mapped
      simpa [decodeLeftInverse.1] using same
  · unfold tWalkstar
    exact congrArg decodeInferT sound.2.2

/-- Canonical map roundtrip for the input substitution of `t_unify_wfs`. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyWfs_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport = s1.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s1 key

/-- Canonical map roundtrip for the result substitution of `t_unify_wfs`. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyWfs_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport = s2.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s2 key

/-- Exact HOL `t_unify_wfs` (`unifyScript.sml:2893-2902`): a successful model
unification result is a well-formed substitution. -/
@[hol "cakeml/compiler/inference/unifyScript.sml" "t_unify_wfs"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem tUnifyWfs (s1 : HolFiniteMapExact Nat InferT) (t1 t2 : InferT)
    (s2 : HolFiniteMapExact Nat InferT)
    (h : tWfs s1 ∧ tUnifyModel s1 t1 t2 = some s2) : tWfs s2 :=
  (tUnifyModelSound s1 t1 t2 s2 h).1

/-- The inference substitution survives the broad-map codec roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyApply_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s1 key

/-- The inference substitution survives the broad-map codec roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyApply_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s2 key

/-- Original `t_unify_apply`: a successful unification normalizes both types
equally under the resulting substitution. The unification model uses
`tUnifyModel` and `tWalkstar`, equal to HOL's definitions for well-formed
substitutions only; outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice. The theorem carries the tWfs s1 premise. -/
@[hol "cakeml/compiler/inference/unifyScript.sml" "t_unify_apply"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem tUnifyApply (s1 : HolFiniteMapExact Nat InferT)
    (s2 : HolFiniteMapExact Nat InferT) (t1 t2 : InferT)
    (h : tWfs s1 ∧ tUnifyModel s1 t1 t2 = some s2) :
    tWalkstar s2 t1 = tWalkstar s2 t2 :=
  (tUnifyModelSound s1 t1 t2 s2 h).2.2

/-- The two inference substitutions survive the broad-map codec roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyApply2_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s1 key

/-- The two inference substitutions survive the broad-map codec roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_tUnifyApply2_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s2 key

/-- Original `t_unify_apply2`: an already-equal pair remains equal after any
successful unification of another pair. The unification model uses
`tUnifyModel` and `tWalkstar`, equal to HOL's definitions for well-formed
substitutions only; outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice. The theorem carries the tWfs s1 premise. -/
@[hol "cakeml/compiler/inference/unifyScript.sml" "t_unify_apply2"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem tUnifyApply2 (s1 : HolFiniteMapExact Nat InferT)
    (s2 : HolFiniteMapExact Nat InferT) (t1' t2' t1 t2 : InferT)
    (h : tWfs s1 ∧ tUnifyModel s1 t1' t2' = some s2 ∧
      tWalkstar s1 t1 = tWalkstar s1 t2) :
    tWalkstar s2 t1 = tWalkstar s2 t2 := by
  have sound := tUnifyModelSound s1 t1' t2' s2 ⟨h.1, h.2.1⟩
  rw [tWalkstarSubmap s1 s2 t1 ⟨sound.2.1, sound.1⟩,
    tWalkstarSubmap s1 s2 t2 ⟨sound.2.1, sound.1⟩]
  exact congrArg (tWalkstar s2) h.2.2

end Flapjack.Compiler.Inference.Unify
