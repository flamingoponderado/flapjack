module

public import Flapjack.Compiler.Inference.Unify.Walk.Term

@[expose] public section

namespace Flapjack.Compiler.Inference.Unify
open Flapjack.HOL.Unification

/-- Canonical substitution parameter roundtrip for `t_walk_def`. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkDef_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_tVR_subst s key

/-- Exact HOL `t_walk_def` (`unifyScript.sml:2079-2082`): decoding first-order
walking through the inference-type encoding. The finite map input uses the
canonical carrier; the walker model inherits the off-well-formedness choice of
the first-order walk and is only identified with HOL under `tWfs`. -/
@[hol "cakeml/compiler/inference/unifyScript.sml" "t_walk_def"
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkDef (s : HolFiniteMapExact Nat InferT) (t : InferT) :
    tWalk s t = decodeInferT
      (walk (s.map2 (fun p => encodeInferT p.2)) (encodeInferT t)) := by
  rfl

end Flapjack.Compiler.Inference.Unify
