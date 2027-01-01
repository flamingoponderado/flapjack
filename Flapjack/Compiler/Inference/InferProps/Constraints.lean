module

public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Unify.Unification.Soundness
public import Flapjack.Compiler.Inference.Unify.Walkstar

@[expose] public section

/-! Structural facts about the source constraint-completion relation. -/
namespace Flapjack.Compiler.Inference.InferProps.Constraints
open Flapjack.Compiler.Inference.Infer.Completion Flapjack.Compiler.Inference.Unify

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsAppend_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsAppend_s3
    (s3 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).lookup key = s3.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).finiteSupport =
        s3.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3) = s3 := by
  cases s3
  exact ⟨rfl, rfl, rfl⟩

private theorem holFmapAsFiniteSupportExistentialWitness_pureAddConstraintsAppend_s2
    (s2 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup = s2.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `pure_add_constraints_append`: completing a concatenated constraint
list is exactly completing its two parts in sequence. The constraint-completion
relation uses `tUnifyModel` and `tWalkstar`, equal to HOL's definitions for
well-formed substitutions only; outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. This theorem has no t_wfs premise.
Length note: HOL is 10 lines from the Theorem line through QED; Lean is 28
lines (2.8x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "pure_add_constraints_append"
  (fmap_as_finite_support_parameters := [s1, s3])
  (fmap_as_finite_support_existentials := [s2])]
theorem pureAddConstraintsAppend (s1 : HolFiniteMapExact Nat InferT)
    (ts1 : List (InferT × InferT)) (s3 : HolFiniteMapExact Nat InferT)
    (ts2 : List (InferT × InferT)) :
    pureAddConstraints s1 (ts1 ++ ts2) s3 ↔
      ∃ s2 : HolFiniteMapExact Nat InferT,
        pureAddConstraints s1 ts1 s2 ∧ pureAddConstraints s2 ts2 s3 := by
  induction ts1 generalizing s1 s3 with
  | nil =>
    constructor
    · intro h
      exact ⟨s1, by simp [pureAddConstraints], h⟩
    · rintro ⟨s2, h1, h2⟩
      simp only [pureAddConstraints] at h1
      cases h1
      exact h2
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    constructor
    · intro h
      simp only [List.cons_append, pureAddConstraints] at h
      rcases h with ⟨mid, huni, hrest⟩
      rcases (ih mid s3).1 hrest with ⟨s2, hpre, hpost⟩
      exact ⟨s2, ⟨mid, huni, hpre⟩, hpost⟩
    · rintro ⟨s2, hpre, hpost⟩
      simp only [pureAddConstraints] at hpre
      rcases hpre with ⟨mid, huni, hpre⟩
      simp only [List.cons_append, pureAddConstraints]
      exact ⟨mid, huni, (ih mid s3).2 ⟨s2, hpre, hpost⟩⟩

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsApply_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsApply_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical input substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsAppend2_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical output substitution survives the broad-map codec. -/
theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsAppend2_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Original local `pure_add_constraints_append2` (`inferPropsScript.sml:815`):
equal norms stay equal after completing one constraint list. The
constraint-completion relation uses `tUnifyModel` and `tWalkstar`, equal to
HOL's definitions for well-formed substitutions only. Outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice. The theorem carries the
tWfs s1 premise.
Length note: HOL is 15 lines from the Theorem line through QED, Lean is 21
lines (1.4x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "pure_add_constraints_append2"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem pureAddConstraintsAppend2 (s1 : HolFiniteMapExact Nat InferT)
    (ts : List (InferT × InferT)) (s2 : HolFiniteMapExact Nat InferT)
    (t1 t2 : InferT)
    (h : tWfs s1 ∧ pureAddConstraints s1 ts s2 ∧
      tWalkstar s1 t1 = tWalkstar s1 t2) :
    tWalkstar s2 t1 = tWalkstar s2 t2 := by
  induction ts generalizing s1 with
  | nil =>
    rcases h with ⟨_, hp, heq⟩
    simp only [pureAddConstraints] at hp
    cases hp
    exact heq
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hw, hp, heq⟩
    simp only [pureAddConstraints] at hp
    rcases hp with ⟨mid, huni, hrest⟩
    have hm : tWfs mid := tUnifyWfs s1 a b mid ⟨hw, huni⟩
    have hmid : tWalkstar mid t1 = tWalkstar mid t2 :=
      tUnifyApply2 s1 mid a b t1 t2 ⟨hw, huni, heq⟩
    exact ih mid ⟨hm, hrest, hmid⟩

/-- Original `pure_add_constraints_apply`: after completing a constraint list,
every pair in it normalizes to equal types under the final substitution. The
constraint-completion relation uses `tUnifyModel` and `tWalkstar`, equal to
HOL's definitions for well-formed substitutions only; outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice. The theorem carries
the tWfs s1 premise.
Length note: HOL is 13 lines from the Theorem line through QED, Lean is 40
lines including the tagged helper `pureAddConstraintsAppend2` (3.1x), the
theorem is 19. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "pure_add_constraints_apply"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem pureAddConstraintsApply (s1 : HolFiniteMapExact Nat InferT)
    (ts : List (InferT × InferT)) (s2 : HolFiniteMapExact Nat InferT)
    (h : tWfs s1 ∧ pureAddConstraints s1 ts s2) :
    (ts.map (fun p => tWalkstar s2 p.1)) =
      (ts.map (fun p => tWalkstar s2 p.2)) := by
  induction ts generalizing s1 with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hw, hp⟩
    simp only [pureAddConstraints] at hp
    rcases hp with ⟨mid, huni, hrest⟩
    have hm : tWfs mid := tUnifyWfs s1 a b mid ⟨hw, huni⟩
    have hmid : tWalkstar mid a = tWalkstar mid b :=
      tUnifyApply s1 mid a b ⟨hw, huni⟩
    have hhead : tWalkstar s2 a = tWalkstar s2 b :=
      pureAddConstraintsAppend2 mid rest s2 a b ⟨hm, hrest, hmid⟩
    have htail := ih mid ⟨hm, hrest⟩
    simp only [List.map_cons, hhead, htail]

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsWfs_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsWfs_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `pure_add_constraints_wfs`: completing constraints from a
well-formed substitution produces a well-formed substitution. The
constraint-completion relation uses `tUnifyModel` and `tWalkstar`, equal to
HOL's definitions for well-formed substitutions only; outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice. The theorem carries the
tWfs s1 premise. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "pure_add_constraints_wfs"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem pureAddConstraintsWfs (s1 : HolFiniteMapExact Nat InferT)
    (ts : List (InferT × InferT)) (s2 : HolFiniteMapExact Nat InferT)
    (h : pureAddConstraints s1 ts s2 ∧ tWfs s1) : tWfs s2 := by
  induction ts generalizing s1 with
  | nil =>
    rcases h with ⟨hp, hw⟩
    simp only [pureAddConstraints] at hp
    cases hp
    exact hw
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hp, hw⟩
    simp only [pureAddConstraints] at hp
    rcases hp with ⟨mid, huni, hrest⟩
    have hm : tWfs mid := tUnifyWfs s1 a b mid ⟨hw, huni⟩
    exact ih mid ⟨hrest, hm⟩

private theorem holFmapAsFiniteSupportParamWitness_subCompletionWfs_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 := by
  cases s1
  exact ⟨rfl, rfl, rfl⟩

private theorem holFmapAsFiniteSupportParamWitness_subCompletionWfs_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 := by
  cases s2
  exact ⟨rfl, rfl, rfl⟩

/-- Original `sub_completion_wfs`: a completed substitution from a well-formed
one is well formed. The constraint-completion relation uses `tUnifyModel` and
`tWalkstar`, equal to HOL's definitions for well-formed substitutions only;
outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a
choice. The theorem carries the tWfs s1 premise. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "sub_completion_wfs"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem subCompletionWfs (n uvars : Nat) (s1 : HolFiniteMapExact Nat InferT)
    (ts : List (InferT × InferT)) (s2 : HolFiniteMapExact Nat InferT)
    (h : tWfs s1 ∧ subCompletion n uvars s1 ts s2) : tWfs s2 :=
  pureAddConstraintsWfs s1 ts s2 ⟨h.2.1, h.1⟩

end Flapjack.Compiler.Inference.InferProps.Constraints
