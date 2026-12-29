module

public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.Structural

@[expose] public section

/-! Soundness prerequisites for expression inference, starting with the
constraint-completion lemmas of `infer_eSoundScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferESound
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.Unify

private theorem finiteMapWitness (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical map parameter witness for `sub_completion_unify`'s first map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionUnify_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  finiteMapWitness s1 key

/-- The canonical map parameter witness for `sub_completion_unify`'s second map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionUnify_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  finiteMapWitness s2 key

/-- Original `sub_completion_unify`: one unifier step at the fresh variable
counter extends a completed constraint list. The source repeats an unused
binder name `n`, so Lean retains a single `n`. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_unify"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem subCompletionUnify (st : InferState) (t1 t2 : InferT)
    (s1 : HolFiniteMapExact Nat InferT) (n : Nat)
    (ts : List (InferT × InferT)) (s2 : HolFiniteMapExact Nat InferT)
    (h : tUnifyModel st.subst t1 t2 = some s1 ∧
      subCompletion n (st.nextUvar + 1) s1 ts s2) :
    subCompletion n st.nextUvar st.subst ((t1, t2) :: ts) s2 := by
  rcases h with ⟨huni, hsub⟩
  unfold subCompletion at hsub ⊢
  rcases hsub with ⟨hpure, hcov, hcheck⟩
  refine ⟨?_, ?_, hcheck⟩
  · simp only [pureAddConstraints]
    exact ⟨s1, huni, hpure⟩
  · intro k hk
    exact hcov k (by omega)

/-- The canonical map parameter witness for `sub_completion_unify2`'s first map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionUnify2_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  finiteMapWitness s1 key

/-- The canonical map parameter witness for `sub_completion_unify2`'s second map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionUnify2_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  finiteMapWitness s2 key

/-- The canonical map parameter witness for `sub_completion_unify2`'s third map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionUnify2_s3
    (s3 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).lookup key = s3.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).finiteSupport =
        s3.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3) = s3 :=
  finiteMapWitness s3 key

/-- Original `sub_completion_unify2`: prepending a unified constraint to a
completed list preserves completion. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_unify2"
  (fmap_as_finite_support_parameters := [s1, s2, s3])]
theorem subCompletionUnify2 (t1 t2 : InferT)
    (s1 : HolFiniteMapExact Nat InferT) (ts : List (InferT × InferT))
    (s2 : HolFiniteMapExact Nat InferT) (n : Nat)
    (s3 : HolFiniteMapExact Nat InferT) (nextUvar : Nat)
    (h : tUnifyModel s1 t1 t2 = some s2 ∧ subCompletion n nextUvar s2 ts s3) :
    subCompletion n nextUvar s1 ((t1, t2) :: ts) s3 := by
  rcases h with ⟨huni, hsub⟩
  unfold subCompletion at hsub ⊢
  rcases hsub with ⟨hpure, hcov, hcheck⟩
  refine ⟨?_, hcov, hcheck⟩
  simp only [pureAddConstraints]
  exact ⟨s2, huni, hpure⟩

/-- The canonical map parameter witness for `sub_completion_infer`'s final map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionInfer_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `sub_completion_infer`: successful expression inference only adds
constraints before a completed continuation. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_infer"
  (fmap_as_finite_support_parameters := [s])]
theorem subCompletionInfer (l : LocErrInfo) (ienv : Env)
    (e : Flapjack.AstHOL.Exp) (st1 : InferState) (t : InferT) (st2 : InferState)
    (n : Nat) (ts2 : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferExpModel l ienv e st1 = (.success t, st2) ∧
      subCompletion n st2.nextUvar st2.subst ts2 s) :
    ∃ ts1 : List (InferT × InferT),
      subCompletion n st1.nextUvar st1.subst (ts1 ++ ts2) s := by
  rcases h with ⟨hinfer, hsub⟩
  obtain ⟨ts, hpure⟩ := inferExpConstraints.1 l ienv e st1 st2 t hinfer
  have hle := inferExpNextUvarMono.1 l ienv e st1 st2 t hinfer
  unfold subCompletion at hsub ⊢
  rcases hsub with ⟨hpure2, hcov, hcheck⟩
  refine ⟨ts, ?_, ?_, hcheck⟩
  · exact (pureAddConstraintsAppend st1.subst ts s ts2).2
      ⟨st2.subst, hpure, hpure2⟩
  · intro k hk
    exact hcov k (by omega)

/-- The canonical map parameter witness for `sub_completion_add_constraints`'s
first map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionAddConstraints_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  finiteMapWitness s1 key

/-- The canonical map parameter witness for `sub_completion_add_constraints`'s
second map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionAddConstraints_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  finiteMapWitness s2 key

/-- The canonical map parameter witness for `sub_completion_add_constraints`'s
third map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionAddConstraints_s3
    (s3 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).lookup key = s3.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3)).finiteSupport =
        s3.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s3) = s3 :=
  finiteMapWitness s3 key

/-- Original `sub_completion_add_constraints`: completing one constraint list
and then a continuation is completing their concatenation. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_add_constraints"
  (fmap_as_finite_support_parameters := [s1, s2, s3])]
theorem subCompletionAddConstraints (s1 : HolFiniteMapExact Nat InferT)
    (ts1 : List (InferT × InferT)) (s2 : HolFiniteMapExact Nat InferT)
    (n nextUvar : Nat) (s3 : HolFiniteMapExact Nat InferT)
    (ts2 : List (InferT × InferT))
    (h : pureAddConstraints s1 ts1 s2 ∧ subCompletion n nextUvar s2 ts2 s3) :
    subCompletion n nextUvar s1 (ts1 ++ ts2) s3 := by
  induction ts1 generalizing s1 with
  | nil =>
    rcases h with ⟨hpure, hsub⟩
    simp only [List.nil_append]
    simp only [pureAddConstraints] at hpure
    cases hpure
    exact hsub
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hpure, hsub⟩
    simp only [pureAddConstraints] at hpure
    rcases hpure with ⟨mid, huni, hrest⟩
    have hrec : subCompletion n nextUvar mid (rest ++ ts2) s3 :=
      ih mid ⟨hrest, hsub⟩
    unfold subCompletion at hrec ⊢
    rcases hrec with ⟨hpureRec, hcov, hcheck⟩
    refine ⟨?_, hcov, hcheck⟩
    simp only [List.cons_append, pureAddConstraints]
    exact ⟨mid, huni, hpureRec⟩

/-- The canonical map parameter witness for `sub_completion_more_vars`'s first
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionMoreVars_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  finiteMapWitness s1 key

/-- The canonical map parameter witness for `sub_completion_more_vars`'s second
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionMoreVars_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  finiteMapWitness s2 key

/-- Original `sub_completion_more_vars`: a completion covering more variables
covers any smaller initial segment. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_more_vars"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem subCompletionMoreVars (m n1 n2 : Nat)
    (s1 : HolFiniteMapExact Nat InferT) (ts : List (InferT × InferT))
    (s2 : HolFiniteMapExact Nat InferT)
    (h : subCompletion m (n1 + n2) s1 ts s2) :
    subCompletion m n1 s1 ts s2 := by
  unfold subCompletion at h ⊢
  rcases h with ⟨hpure, hcov, hcheck⟩
  refine ⟨hpure, ?_, hcheck⟩
  intro k hk
  exact hcov k (by omega)

end Flapjack.Compiler.Inference.InferESound
