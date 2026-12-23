module

public import Flapjack.Compiler.Inference.Unify.WorklistVars
public import Flapjack.HOL.Unification.Walkstar
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

@[expose] public section

/-! Variables of encoded lists after first-order normalization. -/

namespace Flapjack.Compiler.Inference.Unify
open Flapjack.HOL.Unification

/-- The canonical substitution survives the finite-map codec roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_varsWalkstarEncodeInferTs_s
    (s : HolFiniteMapExact Nat (Term Atom)) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  holFmapAsFiniteSupportParamWitness_vR_subst s key

@[hol "cakeml/compiler/inference/unifyScript.sml" "vars_walkstar_encode_infer_ts"
  (fmap_as_finite_support_parameters := [s])]
theorem varsWalkstarEncodeInferTs (s : HolFiniteMapExact Nat (Term Atom)) (hw : wfs s)
    (ts : List InferT) :
    Set.ofPred (vars (walkstar s (encodeInferTs ts))) =
      Set.sUnion (Set.image (fun t => Set.ofPred (vars (walkstar s (encodeInferT t))))
        {t | t ∈ ts}) := by
  induction ts with
  | nil =>
    apply Set.ext
    intro v
    rw [walkstarEq s hw]
    simp [encodeInferTs, walk, vars]
  | cons t ts ih =>
    apply Set.ext
    intro v
    rw [walkstarEq s hw]
    simp only [encodeInferTs, walk, vars, Set.mem_ofPred_eq, Set.mem_sUnion, Set.mem_image]
    have ihv : vars (walkstar s (encodeInferTs ts)) v ↔
        ∃ i ∈ ts, vars (walkstar s (encodeInferT i)) v := by
      have h := Set.ext_iff.mp ih v
      simp only [Set.mem_ofPred_eq, Set.mem_sUnion, Set.mem_image] at h
      constructor
      · intro hv
        rcases h.mp hv with ⟨t, ⟨i, hi, rfl⟩, ht⟩
        exact ⟨i, hi, by simpa only [Set.mem_ofPred_eq] using ht⟩
      · rintro ⟨i, hi, hv⟩
        exact h.mpr ⟨Set.ofPred (vars (walkstar s (encodeInferT i))), ⟨i, hi, rfl⟩,
          by simpa only [Set.mem_ofPred_eq] using hv⟩
    rw [ihv]
    constructor
    · rintro (hv | ⟨i, hi, hv⟩)
      · refine ⟨Set.ofPred (vars (walkstar s (encodeInferT t))),
          ⟨t, by simp, rfl⟩, ?_⟩
        simpa only [Set.mem_ofPred_eq] using hv
      · refine ⟨Set.ofPred (vars (walkstar s (encodeInferT i))),
          ⟨i, List.mem_cons_of_mem t hi, rfl⟩, ?_⟩
        simpa only [Set.mem_ofPred_eq] using hv
    · rintro ⟨_, ⟨x, hx, rfl⟩, hv⟩
      simp only [Set.mem_ofPred_eq] at hv
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl hv
      · exact Or.inr ⟨x, hx, hv⟩

end Flapjack.Compiler.Inference.Unify
