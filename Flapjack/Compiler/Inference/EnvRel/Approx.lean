module

public import Flapjack.Misc.SetCoe
public import Flapjack.Compiler.Inference.EnvRel
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.PreservesCheck
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.Compose
public import Flapjack.Compiler.Inference.InferProps.DeBruijn
public import Flapjack.Compiler.Inference.Unify.Walkstar.Submap
public import Flapjack.Compiler.Inference.Unify.Walkstar.Idempotent

@[expose] public section

/-! Source-shaped approximation for inference type schemes. -/
namespace Flapjack.Compiler.Inference.EnvRel
open Flapjack.Compiler.Inference.Infer Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.Unify

/-- Source-shaped scheme approximation. Its clauses are HOL's
    `tscheme_approx_def`, with `s` as the canonical finite-map parameter. The
    model equals HOL's definition on well-formed substitutions only (`t_wfs`),
    because outside well-formedness HOL leaves the walker/normalizer choice
    unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "tscheme_approx_def"
  (fmap_as_finite_support_parameters := [s]) (equal_on_wfs_substitutions)]
noncomputable def tschemeApproxModel (maxTvs : Nat) (s : HolFiniteMapExact Nat InferT)
    (left right : Nat × InferT) : Prop :=
  ∃ subst : List InferT, subst.length = right.1 ∧
    (∀ t ∈ subst, checkT (maxTvs + left.1) s.domain t) ∧
    ∀ inst : List InferT, inst.length = left.1 →
      tWalkstar s (inferDeBruijnSubst inst left.2) =
      tWalkstar s (inferDeBruijnSubst (subst.map (inferDeBruijnSubst inst)) right.2)

private theorem finiteMapParamWitness (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical map parameter witness for the approximation definition. -/
theorem holFmapAsFiniteSupportParamWitness_tschemeApproxModel_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitness s key

/-- The canonical map parameter witness for the approximation reflexivity
theorem. -/
theorem holFmapAsFiniteSupportParamWitness_tschemeApproxModelRefl_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitness s key

/-- Original `tscheme_approx_refl`: scheme approximation is reflexive. The
approximation model's normalizer is equal to HOL's definition for well-formed
substitutions only; outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "tscheme_approx_refl"
  (fmap_as_finite_support_parameters := [s])]
theorem tschemeApproxModelRefl (maxTvs : Nat) (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (t : InferT) : tschemeApproxModel maxTvs s (tvs, t) (tvs, t) := by
  refine ⟨(List.range tvs).map InferT.varDb, by simp, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    apply (checkT_varDb (maxTvs + tvs) i s.domain).2
    omega
  · intro inst length
    have ident : ((List.range tvs).map InferT.varDb).map (inferDeBruijnSubst inst) = inst := by
      apply List.ext_getElem
      · simpa using length.symm
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi : i < inst.length := hi2
        simp [inferDeBruijnSubst, hi]
    rw [ident]

/-- The canonical map parameter witness for the approximation instantiation
theorem. -/
theorem holFmapAsFiniteSupportParamWitness_tschemeApproxModelThm_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitness s key

/-- Original `tscheme_approx_thm`: an instantiation checked against the empty
set can be moved through a scheme approximation. The approximation model's
normalizer is equal to HOL's definition for well-formed substitutions only;
outside t_wfs HOL leaves t_walkstar unspecified and Lean makes a choice; this
theorem carries the t_wfs s premise. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "tscheme_approx_thm"
  (fmap_as_finite_support_parameters := [s])]
theorem tschemeApproxModelThm (t2 : InferT) (maxTvs : Nat)
    (s : HolFiniteMapExact Nat InferT) (tvs tvs2 : Nat) (t : InferT)
    (_hw : tWfs s) (ha : tschemeApproxModel maxTvs s (tvs, t) (tvs2, t2)) :
    ∀ inst : List InferT, inst.length = tvs ∧ (∀ x ∈ inst, checkT maxTvs (fun _ => False) x) →
      ∃ subst : List InferT, subst.length = tvs2 ∧ (∀ x ∈ subst, checkT maxTvs s.domain x) ∧
        tWalkstar s (inferDeBruijnSubst inst t) = tWalkstar s (inferDeBruijnSubst subst t2) := by
  intro inst hi
  obtain ⟨subst, len, checked, equal⟩ := ha
  refine ⟨subst.map (inferDeBruijnSubst inst), by simpa using len, ?_, equal inst hi.1⟩
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  apply checkTInferDeBruijnSubst inst y maxTvs s.domain
  constructor
  · simpa [hi.1] using checked y hy
  · intro x hx
    refine checkTMore5.1 x (fun _ => False) maxTvs (hi.2 x hx) s.domain ?_
    intro v hv
    cases hv

/-- The canonical map parameter witness for approximation transitivity. -/
theorem holFmapAsFiniteSupportParamWitness_tschemeApproxModelTrans_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitness s key

/-- Original `tscheme_approx_trans`: scheme approximation is transitive. The
approximation model's normalizer is equal to HOL's definition for well-formed
substitutions only; outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "tscheme_approx_trans"
  (fmap_as_finite_support_parameters := [s])]
theorem tschemeApproxModelTrans (maxTvs : Nat) (s : HolFiniteMapExact Nat InferT)
    (tvs1 : Nat) (t1 : InferT) (tvs2 : Nat) (t2 : InferT) (tvs3 : Nat) (t3 : InferT)
    (h : tschemeApproxModel maxTvs s (tvs1, t1) (tvs2, t2) ∧
      tschemeApproxModel 0 s (tvs2, t2) (tvs3, t3)) :
    tschemeApproxModel maxTvs s (tvs1, t1) (tvs3, t3) := by
  obtain ⟨xs, hxs, checks, first⟩ := h.1
  obtain ⟨ys, hys, checkys, second⟩ := h.2
  refine ⟨ys.map (inferDeBruijnSubst xs), by simpa using hys, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    apply checkTInferDeBruijnSubst xs y (maxTvs + tvs1) s.domain
    constructor
    · have hy' := checkTMore2.1 y tvs2 s.domain (by simpa using checkys y hy) (maxTvs + tvs1)
      simpa [hxs] using hy'
    · exact checks
  · intro inst hi
    have hfirst := first inst hi
    have hsecond := second (xs.map (inferDeBruijnSubst inst)) (by simpa using hxs)
    rw [hfirst, hsecond]
    congr 1
    have heq : (ys.map (inferDeBruijnSubst xs)).map (inferDeBruijnSubst inst) =
        ys.map (inferDeBruijnSubst (xs.map (inferDeBruijnSubst inst))) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro y hy
      apply (inferDeBruijnSubstTwice inst xs s.domain).1 y
      simpa [hxs] using checkys y hy
    rw [heq]

/-- The canonical map parameter witness for weakening from s1 to s2. -/
theorem holFmapAsFiniteSupportParamWitness_tschemeApproxWeakening_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport = s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  finiteMapParamWitness s1 key

/-- The canonical result-map parameter witness for weakening from s1 to s2. -/
theorem holFmapAsFiniteSupportParamWitness_tschemeApproxWeakening_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport = s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  finiteMapParamWitness s2 key

/-- Original `tscheme_approx_weakening`: extending the map below a
well-formed supermap and enlarging the enclosing type-variable bound preserves
approximation. The approximation model's normalizer is equal to HOL's
definition for well-formed substitutions only; outside t_wfs HOL leaves
t_walkstar unspecified and Lean makes a choice; this theorem carries t_wfs s2. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "tscheme_approx_weakening"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem tschemeApproxWeakening (tvs tvs' : Nat) (s1 : HolFiniteMapExact Nat InferT)
    (s2 : HolFiniteMapExact Nat InferT) (ts1 ts2 : Nat × InferT)
    (h : tschemeApproxModel tvs s1 ts1 ts2 ∧ tWfs s2 ∧ s1.submap s2 ∧ tvs ≤ tvs') :
    tschemeApproxModel tvs' s2 ts1 ts2 := by
  rcases ts1 with ⟨tvs1, t1⟩
  rcases ts2 with ⟨tvs2, t2⟩
  rcases h with ⟨⟨subst, len, checked, equal⟩, hw2, hsub, hle⟩
  refine ⟨subst, len, ?_, ?_⟩
  · intro x hx
    have hsubdom : ∀ k, k ∈ s1.domain → k ∈ s2.domain := by
      intro k hk
      change s1.lookup k ≠ none at hk
      change s2.lookup k ≠ none
      cases hv : s1.lookup k with
      | none => exact absurd hv hk
      | some v =>
        have hs := hsub k v hv
        simp [hs]
    have h1 := checkTMore5.1 x (fun k => k ∈ s1.domain) (tvs + tvs1)
      (checked x hx) (fun k => k ∈ s2.domain) hsubdom
    have h2 := checkTMore2.1 x (tvs + tvs1) (fun k => k ∈ s2.domain) h1
      (tvs' - tvs)
    have hbound : (tvs' - tvs) + (tvs + tvs1) = tvs' + tvs1 := by omega
    simpa [hbound] using h2
  · intro inst hi
    have heq := equal inst hi
    calc
      tWalkstar s2 (inferDeBruijnSubst inst t1)
          = tWalkstar s2 (tWalkstar s1 (inferDeBruijnSubst inst t1)) :=
            tWalkstarSubmap s1 s2 _ ⟨hsub, hw2⟩
      _ = tWalkstar s2 (tWalkstar s1
            (inferDeBruijnSubst (subst.map (inferDeBruijnSubst inst)) t2)) := by
            rw [heq]
      _ = tWalkstar s2 (inferDeBruijnSubst (subst.map (inferDeBruijnSubst inst)) t2) :=
            (tWalkstarSubmap s1 s2 _ ⟨hsub, hw2⟩).symm

/-- The canonical map parameter witness for the zero-scheme approximation. -/
theorem holFmapAsFiniteSupportParamWitness_tschemeApproxZero_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport = s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapParamWitness s key

/-- Original `tscheme_approx0`: the empty scheme approximated by a normalised
type is related to the original scheme. The approximation model's normalizer
is equal to HOL's definition for well-formed substitutions only; outside t_wfs
HOL leaves t_walkstar unspecified and Lean makes a choice; this theorem
carries the t_wfs s premise. -/
@[hol "cakeml/compiler/inference/proofs/envRelScript.sml" "tscheme_approx0"
  (fmap_as_finite_support_parameters := [s])]
theorem tschemeApproxZero (tvs : Nat) (s : HolFiniteMapExact Nat InferT) (t : InferT)
    (hw : tWfs s) : tschemeApproxModel tvs s (0, t) (0, tWalkstar s t) := by
  refine ⟨[], rfl, ?_, ?_⟩
  · intro x hx
    simp at hx
  · intro inst hi
    cases inst with
    | nil => simp [inferDeBruijnSubstId.1, tWalkstarIdempotent s hw t]
    | cons x xs => simp at hi

end Flapjack.Compiler.Inference.EnvRel
