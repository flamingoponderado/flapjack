module

public import Flapjack.Compiler.Inference.Infer.Generalise
public import Flapjack.Compiler.Inference.InferProps.InfTidsUnify

@[expose] public section

/-! Identifier-set equality under generalization. -/

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.Compiler.Inference.Infer
open Flapjack.Compiler.Inference.Infer.Generalise

private theorem infSetTidsListOfForall₂ (ts ts' : List InferT)
    (h : List.Forall₂ (fun x y => infSetTids x = infSetTids y) ts ts') :
    infSetTidsList ts = infSetTidsList ts' := by
  induction h with
  | nil => rfl
  | cons hhead _ ih =>
    funext id
    simp only [infSetTidsList]
    rw [hhead, ih]

mutual
private theorem generaliseSetTidsType (minimum next : Nat)
    (subst : HolFiniteMapExact Nat Nat) (t : InferT)
    (e : Nat) (subst' : HolFiniteMapExact Nat Nat) (t' : InferT)
    (h : generaliseMap minimum next subst t = (e, subst', t')) :
    infSetTids t' = infSetTids t := by
  cases t with
  | varDb n =>
    simp only [generaliseMap, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩
    rfl
  | uvar n =>
    simp only [generaliseMap] at h
    cases hl : subst.lookup n with
    | some v =>
      simp only [hl] at h
      rcases h with ⟨_, _, rfl⟩
      funext id
      simp [infSetTids]
    | none =>
      simp only [hl] at h
      split at h
      · rcases h with ⟨_, _, rfl⟩
        funext id
        simp [infSetTids]
      · rcases h with ⟨_, _, rfl⟩
        rfl
  | app ts name =>
    simp only [generaliseMap] at h
    cases hgl : generaliseListMap minimum next subst ts with
    | mk count rest =>
      cases rest with
      | mk subst1 ts1 =>
        simp only [hgl] at h
        have hrel := generaliseSetTidsList minimum next subst ts count subst1 ts1 hgl
        have hlist := infSetTidsListOfForall₂ ts ts1 hrel
        rcases h with ⟨_, _, rfl⟩
        funext id
        simp only [infSetTids, hlist]
termination_by sizeOf t

private theorem generaliseSetTidsList (minimum next : Nat)
    (subst : HolFiniteMapExact Nat Nat) (ts : List InferT)
    (e : Nat) (subst' : HolFiniteMapExact Nat Nat) (ts' : List InferT)
    (h : generaliseListMap minimum next subst ts = (e, subst', ts')) :
    List.Forall₂ (fun x y => infSetTids x = infSetTids y) ts ts' := by
  cases ts with
  | nil =>
    simp only [generaliseListMap, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩
    exact List.Forall₂.nil
  | cons t ts =>
    simp only [generaliseListMap] at h
    cases hg : generaliseMap minimum next subst t with
    | mk count rest => cases rest with
      | mk subst1 t1 =>
        simp only [hg] at h
        cases hgl : generaliseListMap minimum (count + next) subst1 ts with
        | mk count' rest =>
          cases rest with
          | mk subst2 ts1 =>
            simp only [hgl] at h
            have hhead :=
              (generaliseSetTidsType minimum next subst t count subst1 t1 hg).symm
            have htail :=
              generaliseSetTidsList minimum (count + next) subst1 ts count' subst2 ts1 hgl
            rcases h with ⟨_, _, rfl⟩
            exact List.Forall₂.cons hhead htail
termination_by sizeOf ts
end

/-- The canonical input map survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseInfSetTids_c
    (c : HolFiniteMapExact Nat Nat) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad c)).lookup key = c.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad c)).finiteSupport =
        c.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad c) = c := by
  cases c
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical output map survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseInfSetTids_f
    (f : HolFiniteMapExact Nat Nat) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport =
        f.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Original `generalise_inf_set_tids`: generalization preserves the complete
set of type identifiers of a type or list of types. The canonical finite-map
generalization model uses the same map representation as the tagged
`generalise_def`.
Length note: HOL is 17 lines from the Theorem line through QED (3951-3967);
Lean is 138 lines in this file including the mutual recursion and witnesses
(about 8.1x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_inf_set_tids"
  (fmap_as_finite_support_parameters := [c, f])]
theorem generaliseInfSetTids :
    (∀ (d : InferT) (a b : Nat) (c : HolFiniteMapExact Nat Nat)
        (e : Nat) (f : HolFiniteMapExact Nat Nat) (g : InferT),
      generaliseMap a b c d = (e, f, g) → infSetTids g = infSetTids d) ∧
    (∀ (d : List InferT) (a b : Nat) (c : HolFiniteMapExact Nat Nat)
        (e : Nat) (f : HolFiniteMapExact Nat Nat) (g : List InferT),
      generaliseListMap a b c d = (e, f, g) →
      List.Forall₂ (fun x y => infSetTids x = infSetTids y) d g) := by
  constructor
  · intro d a b c e f g h
    exact generaliseSetTidsType a b c d e f g h
  · intro d a b c e f g h
    exact generaliseSetTidsList a b c d e f g h

end Flapjack.Compiler.Inference.InferProps
