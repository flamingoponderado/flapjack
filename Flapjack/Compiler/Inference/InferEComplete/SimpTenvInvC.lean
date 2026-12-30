module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.Unify.Compat
public import Flapjack.FiniteMap.AlistExact.Lookup

@[expose] public section

/-! `simp_tenv_invC` and its three local lemmas from
`infer_eCompleteScript.sml`, before the `infer_p_complete` walk. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.Unify

/-- Original `simp_tenv_invC_def`: the environment-list inverse condition
between the source value environment and the declaratively typed one.
The qualifier `equal_on_wfs_substitutions` records that this definition equals
HOL's definition only under t_wfs. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "simp_tenv_invC_def"
  (fmap_as_finite_support_parameters := [s]) (equal_on_wfs_substitutions)]
noncomputable def simpTenvInvC {α : Type} (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (tenv : List (α × InferT))
    (tenvE : List (α × SemanticT)) : Prop :=
  (∀ (n : α) (t : SemanticT),
      holALookup tenvE n = some t →
        checkFreevars tvs [] t = true ∧
          ∃ t' : InferT, holALookup tenv n = some t' ∧
            unconvertT t = tWalkstar s t') ∧
  (∀ (n : α) (t' : InferT),
      holALookup tenv n = some t' → ∃ t : SemanticT, holALookup tenvE n = some t)

/-- Canonical finite-support witness for theorem parameters. -/
private theorem finiteMapWitnessAll (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

private theorem holFmapAsFiniteSupportParamWitness_simpTenvInvC_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitnessAll s key

private theorem holFmapAsFiniteSupportParamWitness_simpTenvInvCEmpty_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitnessAll s key

private theorem holFmapAsFiniteSupportParamWitness_simpTenvInvCMore_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitnessAll s key

private theorem holFmapAsFiniteSupportParamWitness_simpTenvInvCMore_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 :=
  finiteMapWitnessAll s0 key

private theorem holFmapAsFiniteSupportParamWitness_simpTenvInvCAppend_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 :=
  finiteMapWitnessAll s0 key

/-- Original `simp_tenv_invC_empty`: the inverse condition holds for empty
environment lists.  The definition `simpTenvInvC` is equal to HOL's definition
for well-formed substitutions only. Outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice.  Length note: HOL is
5 lines (1105-1109), Lean is 7 lines (about 1.4x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "simp_tenv_invC_empty"
  (fmap_as_finite_support_parameters := [s])]
theorem simpTenvInvCEmpty {α : Type} (s : HolFiniteMapExact Nat InferT)
    (n : Nat) :
    simpTenvInvC s n ([] : List (α × InferT))
      ([] : List (α × SemanticT)) := by
  simp [simpTenvInvC, holALookup]

/-- Original `simp_tenv_invC_more`: compatibility of the substitution carries
the environment-list inverse condition to the extended substitution.  The
definition `simpTenvInvC` is equal to HOL's definition for well-formed
substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar unspecified and
Lean makes a choice.  HOL's binder `s'` is named `s0` to avoid a prime-suffixed
parameter witness name.  Length note: HOL is 10 lines (1111-1120), Lean is 43
lines including the two parameter witnesses (about 4.3x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "simp_tenv_invC_more"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem simpTenvInvCMore {α : Type} (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (tenv : List (α × InferT)) (tenvE : List (α × SemanticT))
    (s0 : HolFiniteMapExact Nat InferT)
    (h : simpTenvInvC s tvs tenv tenvE ∧ tCompat s s0) :
    simpTenvInvC s0 tvs tenv tenvE := by
  rcases h with ⟨hC, hcompat⟩
  unfold tCompat at hcompat
  rcases hcompat with ⟨hwS, hwS0, hstep⟩
  unfold simpTenvInvC at hC ⊢
  constructor
  · intro n t hlook
    obtain ⟨hfree, t', hlookT, heq⟩ := hC.1 n t hlook
    refine ⟨hfree, t', hlookT, ?_⟩
    have hcheck : Infer.checkT tvs (fun _ => False) (unconvertT t) :=
      checkFreevarsToCheckT tvs t () hfree
    have hfix := tWalkstarNoVars tvs (unconvertT t) s0 ⟨hwS0, hcheck⟩
    have hcomp : tWalkstar s0 (unconvertT t) = tWalkstar s0 t' := by
      have hstepT := hstep t'
      rwa [← heq] at hstepT
    rw [hfix] at hcomp
    exact hcomp
  · intro n t' hlookT
    exact hC.2 n t' hlookT

/-- Original `simp_tenv_invC_append`: appending two environment pairs that both
satisfy the inverse condition preserves it.  The definition `simpTenvInvC` is
equal to HOL's definition for well-formed substitutions only. Outside t_wfs HOL
leaves t_unify/t_walkstar unspecified and Lean makes a choice.  HOL's binder
`s''` is named `s0` to avoid a prime-suffixed parameter witness name.  Length
note: HOL is 10 lines (1122-1131), Lean is 64 lines including the parameter
witness (about 6.4x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "simp_tenv_invC_append"
  (fmap_as_finite_support_parameters := [s0])]
theorem simpTenvInvCAppend {α : Type} (s0 : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (tenv : List (α × InferT))
    (tenvE : List (α × SemanticT)) (tenv' : List (α × InferT))
    (tenvE' : List (α × SemanticT))
    (h : simpTenvInvC s0 tvs tenv tenvE ∧
      simpTenvInvC s0 tvs tenv' tenvE') :
    simpTenvInvC s0 tvs (tenv' ++ tenv) (tenvE' ++ tenvE) := by
  rcases h with ⟨h1, h2⟩
  unfold simpTenvInvC at h1 h2 ⊢
  constructor
  · intro n t hlook
    rw [holALookup_append] at hlook
    cases hleft : holALookup tenvE' n with
    | some v =>
      rw [hleft] at hlook
      simp only [Option.some.injEq] at hlook
      subst t
      obtain ⟨hfree, t', hlookT, heq⟩ := h2.1 n v hleft
      refine ⟨hfree, t', ?_, heq⟩
      simp [holALookup_append, hlookT]
    | none =>
      rw [hleft] at hlook
      have hnoneT' : holALookup tenv' n = none := by
        cases hv : holALookup tenv' n with
        | none => rfl
        | some v =>
          obtain ⟨u, hu⟩ := h2.2 n v hv
          rw [hleft] at hu
          cases hu
      obtain ⟨hfree, t', hlookT, heq⟩ := h1.1 n t hlook
      refine ⟨hfree, t', ?_, heq⟩
      simp [holALookup_append, hnoneT', hlookT]
  · intro n t' hlookT
    rw [holALookup_append] at hlookT
    cases hleft : holALookup tenv' n with
    | some v =>
      rw [hleft] at hlookT
      simp only [Option.some.injEq] at hlookT
      subst t'
      obtain ⟨t, ht⟩ := h2.2 n v hleft
      refine ⟨t, ?_⟩
      simp [holALookup_append, ht]
    | none =>
      rw [hleft] at hlookT
      have hnoneE' : holALookup tenvE' n = none := by
        cases hu : holALookup tenvE' n with
        | none => rfl
        | some u =>
          obtain ⟨_, t0, hlookTen', _⟩ := h2.1 n u hu
          rw [hleft] at hlookTen'
          cases hlookTen'
      obtain ⟨t, ht⟩ := h1.2 n t' hlookT
      refine ⟨t, ?_⟩
      simp [holALookup_append, hnoneE', ht]

end Flapjack.Compiler.Inference.InferEComplete
