module

public import Flapjack.Compiler.Inference.EnvRel
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.Infer.Pattern
public import Flapjack.Compiler.Inference.Infer.Primitive
public import Flapjack.Compiler.Inference.Infer.Core
public import Flapjack.Compiler.Inference.Infer.DeBruijn
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.Unify.Walkstar.Idempotent
public import Flapjack.Translator.Monadic.MonadBase

@[expose] public section

/-! Soundness prerequisites for expression inference, starting with the
constraint-completion lemmas of `infer_eSoundScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferESound
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Core
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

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

/-- The canonical map parameter witness for `sub_completion_infer_es`'s final
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionInferEs_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `sub_completion_infer_es`: successful expression-list inference
only adds constraints before a completed continuation. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_infer_es"
  (fmap_as_finite_support_parameters := [s])]
theorem subCompletionInferEs (l : LocErrInfo) (cenv : Env)
    (es : List Flapjack.AstHOL.Exp) (st1 : InferState) (t : List InferT)
    (st2 : InferState) (n : Nat) (ts2 : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferExpListModel l cenv es st1 = (.success t, st2) ∧
      subCompletion n st2.nextUvar st2.subst ts2 s) :
    ∃ ts1 : List (InferT × InferT),
      subCompletion n st1.nextUvar st1.subst (ts1 ++ ts2) s := by
  revert st1 t st2 h
  induction es with
  | nil =>
    intro st1 t st2 h
    rcases h with ⟨hinfer, hsub⟩
    simp only [inferExpListModel, ret, Prod.mk.injEq, Exc.success.injEq] at hinfer
    rcases hinfer with ⟨rfl, rfl⟩
    refine ⟨[], ?_⟩
    simpa using hsub
  | cons e es ih =>
    intro st1 t st2 h
    rcases h with ⟨hinfer, hsub⟩
    simp only [inferExpListModel] at hinfer
    rw [bindSuccess] at hinfer
    rcases hinfer with ⟨t1, stMid, hhead, htail⟩
    rw [bindSuccess] at htail
    rcases htail with ⟨tsRest, stRest, hrest, hret⟩
    simp only [ret, Prod.mk.injEq, Exc.success.injEq] at hret
    rcases hret with ⟨rfl, rfl⟩
    obtain ⟨tsTail, htailSub⟩ := ih stMid tsRest stRest ⟨hrest, hsub⟩
    obtain ⟨tsHead, hheadSub⟩ := subCompletionInfer l cenv e st1 t1 stMid n
      (tsTail ++ ts2) s ⟨hhead, htailSub⟩
    refine ⟨tsHead ++ tsTail, ?_⟩
    rw [List.append_assoc]
    exact hheadSub

/-- The canonical map parameter witness for `sub_completion_infer_funs`'s final
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionInferFuns_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `sub_completion_infer_funs`: successful mutually recursive
function inference only adds constraints before a completed continuation. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_infer_funs"
  (fmap_as_finite_support_parameters := [s])]
theorem subCompletionInferFuns (l : LocErrInfo) (ienv : Env)
    (funs : List (MlString × MlString × Flapjack.AstHOL.Exp))
    (st1 : InferState) (t : List InferT) (st2 : InferState)
    (n : Nat) (ts2 : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferFunsModel l ienv funs st1 = (.success t, st2) ∧
      subCompletion n st2.nextUvar st2.subst ts2 s) :
    ∃ ts1 : List (InferT × InferT),
      subCompletion n st1.nextUvar st1.subst (ts1 ++ ts2) s := by
  revert st1 t st2 h
  induction funs with
  | nil =>
    intro st1 t st2 h
    rcases h with ⟨hinfer, hsub⟩
    simp only [inferFunsModel, ret, Prod.mk.injEq, Exc.success.injEq] at hinfer
    rcases hinfer with ⟨rfl, rfl⟩
    refine ⟨[], ?_⟩
    simpa using hsub
  | cons entry funs ih =>
    rcases entry with ⟨f, x, e⟩
    intro st1 t st2 h
    rcases h with ⟨hinfer, hsub⟩
    simp only [inferFunsModel] at hinfer
    rw [bindSuccess] at hinfer
    rcases hinfer with ⟨uvar, stFresh, hfresh, hbody⟩
    simp only [HOLState.freshUvar, Prod.mk.injEq, Exc.success.injEq] at hfresh
    rcases hfresh with ⟨rfl, rfl⟩
    rw [bindSuccess] at hbody
    rcases hbody with ⟨tHead, stHead, hExp, hbody2⟩
    rw [bindSuccess] at hbody2
    rcases hbody2 with ⟨tsTail, stTail, hFuns, hret⟩
    simp only [ret, Prod.mk.injEq, Exc.success.injEq] at hret
    rcases hret with ⟨rfl, rfl⟩
    let env' : Env :=
      { ienv with infV := nsBind x (0, InferT.uvar st1.nextUvar) ienv.infV }
    let stFresh' : InferState := { st1 with nextUvar := st1.nextUvar + 1 }
    obtain ⟨tsTailPre, hTailSub⟩ := ih stHead tsTail stTail ⟨hFuns, hsub⟩
    obtain ⟨tsHead, hHeadSub⟩ := subCompletionInfer l env' e stFresh'
      tHead stHead n (tsTailPre ++ ts2) s ⟨hExp, hTailSub⟩
    have hWeak : subCompletion n st1.nextUvar st1.subst
        (tsHead ++ (tsTailPre ++ ts2)) s :=
      subCompletionMoreVars n st1.nextUvar 1 st1.subst
        (tsHead ++ (tsTailPre ++ ts2)) s (by simpa using hHeadSub)
    refine ⟨tsHead ++ tsTailPre, ?_⟩
    rw [List.append_assoc]
    exact hWeak

/-- The canonical map parameter witness for `sub_completion_apply`'s first
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionApply_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  finiteMapWitness s1 key

/-- The canonical map parameter witness for `sub_completion_apply`'s second
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionApply_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  finiteMapWitness s2 key

/-- Original `sub_completion_apply`: a completion of constraints preserves
equality under normalization. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_apply"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem subCompletionApply (n uvars : Nat)
    (s1 : HolFiniteMapExact Nat InferT) (ts : List (InferT × InferT))
    (s2 : HolFiniteMapExact Nat InferT) (t1 t2 : InferT)
    (h : tWfs s1 ∧ tWalkstar s1 t1 = tWalkstar s1 t2 ∧
      subCompletion n uvars s1 ts s2) :
    tWalkstar s2 t1 = tWalkstar s2 t2 := by
  induction ts generalizing s1 with
  | nil =>
    rcases h with ⟨_, hwalk, hsub⟩
    unfold subCompletion at hsub
    rcases hsub with ⟨hpure, _, _⟩
    simp only [pureAddConstraints] at hpure
    cases hpure
    exact hwalk
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hw, hwalk, hsub⟩
    unfold subCompletion at hsub
    rcases hsub with ⟨hpure, hcov, hcheck⟩
    simp only [pureAddConstraints] at hpure
    rcases hpure with ⟨mid, huni, hrest⟩
    have hwMid := tUnifyWfs s1 a b mid ⟨hw, huni⟩
    have hwalkMid := tUnifyApply2 s1 mid a b t1 t2 ⟨hw, huni, hwalk⟩
    exact ih mid ⟨hwMid, hwalkMid, ⟨hrest, hcov, hcheck⟩⟩

/-- The canonical map parameter witness for `sub_completion_apply_list`'s first
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionApplyList_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  finiteMapWitness s1 key

/-- The canonical map parameter witness for `sub_completion_apply_list`'s second
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionApplyList_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  finiteMapWitness s2 key

/-- Original `sub_completion_apply_list`: a completion of constraints preserves
list-wide equality under normalization. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_apply_list"
  (fmap_as_finite_support_parameters := [s1, s2])]
theorem subCompletionApplyList (n uvars : Nat)
    (s1 : HolFiniteMapExact Nat InferT) (ts : List (InferT × InferT))
    (s2 : HolFiniteMapExact Nat InferT) (ts1 ts2 : List InferT)
    (h : tWfs s1 ∧ ts1.map (tWalkstar s1) = ts2.map (tWalkstar s1) ∧
      subCompletion n uvars s1 ts s2) :
    ts1.map (tWalkstar s2) = ts2.map (tWalkstar s2) := by
  revert h
  revert ts2
  induction ts1 with
  | nil =>
    intro ts2 h
    rcases h with ⟨hw, hwalk, hsub⟩
    cases ts2 with
    | nil => rfl
    | cons y ys => simp at hwalk
  | cons x xs ih =>
    intro ts2 h
    rcases h with ⟨hw, hwalk, hsub⟩
    cases ts2 with
    | nil => simp at hwalk
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hwalk
      rcases hwalk with ⟨hhead, htail⟩
      have hhead2 := subCompletionApply n uvars s1 ts s2 x y
        ⟨hw, hhead, hsub⟩
      have htail2 := ih ys ⟨hw, htail, hsub⟩
      simp [hhead2, htail2]

private theorem subCompletionPrefixOfPure (n n1 n2 : Nat)
    (s1 : HolFiniteMapExact Nat InferT) (s2 : HolFiniteMapExact Nat InferT)
    (s : HolFiniteMapExact Nat InferT)
    (ts extra : List (InferT × InferT))
    (hsub : subCompletion n n2 s2 extra s)
    (hpure : pureAddConstraints s1 ts s2) (hle : n1 ≤ n2) :
    ∃ ts' : List (InferT × InferT),
      subCompletion n n1 s1 (ts' ++ extra) s := by
  unfold subCompletion at hsub ⊢
  rcases hsub with ⟨hpure2, hcov, hcheck⟩
  refine ⟨ts, ?_, ?_, hcheck⟩
  · exact (pureAddConstraintsAppend s1 ts s extra).2 ⟨s2, hpure, hpure2⟩
  · intro k hk
    exact hcov k (by omega)

/-- The canonical map parameter witness for `sub_completion_infer_p`'s final
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionInferP_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `sub_completion_infer_p`: successful pattern inference only adds
constraints before a completed continuation. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_infer_p"
  (fmap_as_finite_support_parameters := [s])]
theorem subCompletionInferP :
    (∀ (l : LocErrInfo) (cenv : Env) (p : Pat) (st : InferState)
      (t : InferT) (env : PatternBindings) (st' : InferState)
      (tvs : Nat) (extra : List (InferT × InferT))
      (s : HolFiniteMapExact Nat InferT),
      inferPatternModel l cenv p st = (.success (t, env), st') ∧
        subCompletion tvs st'.nextUvar st'.subst extra s →
      ∃ ts : List (InferT × InferT),
        subCompletion tvs st.nextUvar st.subst (ts ++ extra) s) ∧
    (∀ (l : LocErrInfo) (cenv : Env) (ps : List Pat) (st : InferState)
      (ts : List InferT) (env : PatternBindings) (st' : InferState)
      (tvs : Nat) (extra : List (InferT × InferT))
      (s : HolFiniteMapExact Nat InferT),
      inferPatternsModel l cenv ps st = (.success (ts, env), st') ∧
        subCompletion tvs st'.nextUvar st'.subst extra s →
      ∃ ts' : List (InferT × InferT),
        subCompletion tvs st.nextUvar st.subst (ts' ++ extra) s) := by
  constructor
  · intro l cenv p st t env st' tvs extra s h
    rcases h with ⟨hinfer, hsub⟩
    obtain ⟨ts, hpure⟩ := inferPatternConstraints.1 l cenv p st t env st' hinfer
    have hle := inferPatternNextUvarMono.1 l cenv p st t env st' hinfer
    exact subCompletionPrefixOfPure tvs st.nextUvar st'.nextUvar
      st.subst st'.subst s ts extra hsub hpure hle
  · intro l cenv ps st ts env st' tvs extra s h
    rcases h with ⟨hinfer, hsub⟩
    obtain ⟨cs, hpure⟩ := inferPatternConstraints.2 l cenv ps st ts env st' hinfer
    have hle := inferPatternNextUvarMono.2 l cenv ps st ts env st' hinfer
    exact subCompletionPrefixOfPure tvs st.nextUvar st'.nextUvar
      st.subst st'.subst s cs extra hsub hpure hle

/-- The canonical map parameter witness for `sub_completion_infer_pes`'s final
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionInferPes_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `sub_completion_infer_pes`: successful pattern-match-case
inference only adds constraints before a completed continuation. The source
binds an unused identifier `t` of an independent type variable; Lean retains it
as `_t` at the same binder position. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_infer_pes"
  (fmap_as_finite_support_parameters := [s])]
theorem subCompletionInferPes {α : Type} (l : LocErrInfo) (ienv : Env)
    (pes : List (Flapjack.AstHOL.Pat × Flapjack.AstHOL.Exp))
    (t1 t2 : InferT) (st1 : InferState) (_t : α) (st2 : InferState)
    (n : Nat) (ts2 : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferPesModel l ienv pes t1 t2 st1 = (.success (), st2) ∧
      subCompletion n st2.nextUvar st2.subst ts2 s) :
    ∃ ts1 : List (InferT × InferT),
      subCompletion n st1.nextUvar st1.subst (ts1 ++ ts2) s := by
  rcases h with ⟨hinfer, hsub⟩
  obtain ⟨ts, hpure⟩ :=
    inferExpConstraints.2.2.1 l ienv pes t1 t2 st1 st2 hinfer
  have hle := inferExpNextUvarMono.2.2.1 l ienv pes t1 t2 st1 st2 hinfer
  exact subCompletionPrefixOfPure n st1.nextUvar st2.nextUvar
    st1.subst st2.subst s ts ts2 hsub hpure hle

/-- The canonical map parameter witness for `sub_completion_check`'s final
map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionCheck_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- The canonical map parameter witness for `sub_completion_check`'s initial
map (HOL binder `s'`, Lean `s0`). -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionCheck_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 :=
  finiteMapWitness s0 key

/-- Original `sub_completion_check`: a completed substitution normalizes the
first `tvs` variables beginning at `uvar` to closed converted types. The source
binder `s'` is named `s0` in Lean. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "sub_completion_check"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem subCompletionCheck (tvs m : Nat) (s : HolFiniteMapExact Nat InferT)
    (uvar : Nat) (s0 : HolFiniteMapExact Nat InferT)
    (extraConstraints : List (InferT × InferT))
    (h : subCompletion m (uvar + tvs) s0 extraConstraints s) :
    ∀ n ∈ List.range tvs,
      checkFreevars m [] (convertT (tWalkstar s (.uvar (uvar + n)))) = true := by
  intro n hn
  rw [List.mem_range] at hn
  unfold subCompletion at h
  rcases h with ⟨_, hcov, hcheck⟩
  have hcovn : s.lookup (uvar + n) ≠ none := hcov (uvar + n) (by omega)
  have hchecked : checkT m (fun _ => False) (tWalkstar s (.uvar (uvar + n))) :=
    hcheck (uvar + n) hcovn
  exact checkTToCheckFreevars m (fun _ => False)
    (tWalkstar s (.uvar (uvar + n))) hchecked

/-- The canonical map parameter witness for `letrec_lemma`'s map. -/
theorem holFmapAsFiniteSupportParamWitness_letrecLemma_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `letrec_lemma`: converting the fresh-uvar list of a mutually
recursive block lines up with converting the inferred function types.
Length note: HOL proof is 19 lines (392-410); Lean proof is about 50 lines
(2.6x), mostly list-range arithmetic and the shifted-state induction. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "letrec_lemma"
  (fmap_as_finite_support_parameters := [s])]
theorem letrecLemma {α β γ : Type} (funs : List (α × β × γ))
    (funsTs : List InferT) (s : HolFiniteMapExact Nat InferT) (st : InferState)
    (h : (List.range funs.length).map
          (fun n => convertT (tWalkstar s (.uvar (st.nextUvar + n)))) =
        funsTs.map (fun t => convertT (tWalkstar s t))) :
    List.zipWith (fun p t => (p.1, t)) funs
        ((List.range funs.length).map
          (fun n => convertT (tWalkstar s (.uvar (st.nextUvar + n))))) =
      List.zipWith (fun p t => (p.1, convertT (tWalkstar s t))) funs funsTs := by
  revert h
  revert funsTs
  revert st
  induction funs with
  | nil =>
    intro st funsTs h
    rfl
  | cons p rest ih =>
    rcases p with ⟨f, x, e⟩
    intro st funsTs h
    cases funsTs with
    | nil =>
      simp [List.range_succ_eq_map] at h
    | cons t0 ts0 =>
      rw [List.length_cons, List.range_succ_eq_map] at h ⊢
      simp only [List.map_cons, List.map_map] at h ⊢
      rw [List.cons.injEq] at h
      rw [List.zipWith_cons_cons, List.zipWith_cons_cons]
      rw [List.cons.injEq]
      constructor
      · rw [Prod.mk.injEq]
        constructor
        · rfl
        · simpa using h.1
      · have htail : (List.range rest.length).map
            (fun n => convertT (tWalkstar s (.uvar ((st.nextUvar + 1) + n)))) =
            ts0.map (fun t => convertT (tWalkstar s t)) := by
          rw [← h.2]
          apply List.map_congr_left
          intro n hn
          simp only [Function.comp_apply]
          have harg : (st.nextUvar + 1) + n = st.nextUvar + Nat.succ n := by omega
          rw [harg]
        have hrec := ih { st with nextUvar := st.nextUvar + 1 } ts0 htail
        have hmap : (List.range rest.length).map
            ((fun n => convertT (tWalkstar s (.uvar (st.nextUvar + n)))) ∘ Nat.succ) =
            (List.range rest.length).map
              (fun n => convertT (tWalkstar s (.uvar
                (({ st with nextUvar := st.nextUvar + 1 }).nextUvar + n)))) := by
          apply List.map_congr_left
          intro n hn
          simp only [Function.comp_apply]
          have harg : st.nextUvar + Nat.succ n = (st.nextUvar + 1) + n := by omega
          rw [harg]
        rw [hmap, hrec]

/-- The canonical map parameter witness for `map_zip_lem`'s map. -/
theorem holFmapAsFiniteSupportParamWitness_mapZipLem_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `map_zip_lem`: the first projection of the converted zipped
letrec bindings is the function-name list. HOL leaves `s` free; Lean binds it
after `funs` and `ts` in its first-occurrence position. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "map_zip_lem"
  (fmap_as_finite_support_parameters := [s])]
theorem mapZipLem {α β γ : Type} (funs : List (α × β × γ))
    (ts : List InferT) (s : HolFiniteMapExact Nat InferT)
    (h : funs.length = ts.length) :
    (List.zip funs ts).map (fun x : (α × β × γ) × InferT =>
      (((fun q : (α × β × γ) × InferT =>
        (q.1.1, convertT (tWalkstar s q.2))) x).1)) =
      funs.map Prod.fst := by
  revert h
  revert ts
  induction funs with
  | nil =>
    intro ts h
    rfl
  | cons p rest ih =>
    rcases p with ⟨a, b, c⟩
    intro ts h
    cases ts with
    | nil => simp at h
    | cons t ts =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zip_cons_cons, List.map_cons]
      rw [ih ts h]

/-- Original `word_tc_cases`: the word type-code cases of the inference type
checker. HOL leaves `wz` free; Lean binds it first in its occurrence position. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "word_tc_cases"]
theorem wordTcCases (wz : WordSize) :
    (wordTc wz = Tword8Num ↔ wz = .w8) ∧
      (wordTc wz = Tword64Num ↔ wz = .w64) := by
  cases wz with
  | w8 => decide
  | w64 => decide

/-- The canonical map parameter witness for
`infer_deBruijn_subst_walkstar`'s map. -/
theorem holFmapAsFiniteSupportParamWitness_inferDeBruijnSubstWalkstar_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `infer_deBruijn_subst_walkstar`: normalizing a substitution whose
entries are already normalized under a well-formed substitution gives the same
walked type. Length note: HOL proof is 16 lines (501-516); Lean proof is about
39 lines (2.4x), replaying infer_t induction with the list motive. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "infer_deBruijn_subst_walkstar"
  (fmap_as_finite_support_parameters := [s])]
theorem inferDeBruijnSubstWalkstar (ts : List InferT) (t : InferT)
    (s : HolFiniteMapExact Nat InferT) (h : tWfs s) :
    tWalkstar s (inferDeBruijnSubst (ts.map (tWalkstar s)) t) =
      tWalkstar s (inferDeBruijnSubst ts t) := by
  have hw := tWalkstarIdempotent s h
  refine InferT.rec
    (motive_1 := fun term => tWalkstar s
      (inferDeBruijnSubst (ts.map (tWalkstar s)) term) =
      tWalkstar s (inferDeBruijnSubst ts term))
    (motive_2 := fun terms => ∀ a ∈ terms,
      tWalkstar s (inferDeBruijnSubst (ts.map (tWalkstar s)) a) =
      tWalkstar s (inferDeBruijnSubst ts a))
    ?_ ?_ ?_ ?_ ?_ t
  · intro n
    rw [(inferDeBruijnSubstAlt (ts.map (tWalkstar s)) n [] 0).1,
      (inferDeBruijnSubstAlt ts n [] 0).1]
    by_cases hn : n < ts.length
    · simp [List.length_map, hn, List.getElem_map]
      exact hw _
    · simp [List.length_map, hn]
  · intro l tc ih
    rw [(inferDeBruijnSubstAlt (ts.map (tWalkstar s)) 0 l tc).2.1]
    rw [(inferDeBruijnSubstAlt ts 0 l tc).2.1]
    rw [(tWalkstarEqn1 s 0
      (l.map (inferDeBruijnSubst (ts.map (tWalkstar s)))) tc h).2]
    rw [(tWalkstarEqn1 s 0 (l.map (inferDeBruijnSubst ts)) tc h).2]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih a ha
  · intro v
    rw [(inferDeBruijnSubstAlt (ts.map (tWalkstar s)) v [] 0).2.2]
    rw [(inferDeBruijnSubstAlt ts v [] 0).2.2]
  · intro a ha
    simp at ha
  · intro head tail hh ht a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hh
    · exact ht a ha

private def OpConstraintsRel (s s' : InferState) : Prop :=
  ∃ ts : List (InferT × InferT), pureAddConstraints s.subst ts s'.subst

private theorem opConstraintsStep : InferStep OpConstraintsRel where
  refl := by
    intro s
    exact ⟨[], by simp [pureAddConstraints]⟩
  trans := by
    intro a b c hab hbc
    rcases hab with ⟨ts1, h1⟩
    rcases hbc with ⟨ts2, h2⟩
    exact ⟨ts1 ++ ts2,
      (pureAddConstraintsAppend a.subst ts1 c.subst ts2).2 ⟨b.subst, h1, h2⟩⟩
  fresh := by
    intro s
    exact ⟨[], by simp [pureAddConstraints]⟩
  unify := by
    intro s t1 t2 m hm
    refine ⟨[(t1, t2)], ?_⟩
    simp only [pureAddConstraints]
    exact ⟨m, hm, rfl⟩

/-- The canonical map parameter witness for
`constrain_op_sub_completion`'s final map. -/
theorem holFmapAsFiniteSupportParamWitness_constrainOpSubCompletion_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `constrain_op_sub_completion`: a successful primitive-operator
constraint preserves the existence of a completion for any continuation. HOL
leaves every variable free; Lean binds them in first-occurrence order as tenv,
st, extra_constraints, s, l, op, ts, st', t. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "constrain_op_sub_completion"
  (fmap_as_finite_support_parameters := [s])]
theorem constrainOpSubCompletion (tenv : TenvValExp) (st : InferState)
    (extraConstraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (l : LocErrInfo) (op : Op)
    (ts : List InferT) (st' : InferState) (t : InferT)
    (h : subCompletion (numTvs tenv) st.nextUvar st.subst extraConstraints s ∧
      constrainOpModel l op ts st' = (.success t, st)) :
    ∃ c : List (InferT × InferT),
      subCompletion (numTvs tenv) st'.nextUvar st'.subst c s := by
  rcases h with ⟨hsub, hrun⟩
  have hkeep := keepsConstrainOpModel opConstraintsStep l op ts st' t st hrun
  obtain ⟨ts0, hpure⟩ := hkeep
  have hle := constrainOpNextUvarMono l op ts st' t st hrun
  obtain ⟨ts1, hts1⟩ := subCompletionPrefixOfPure (numTvs tenv)
    st'.nextUvar st.nextUvar st'.subst st.subst s ts0 extraConstraints
    hsub hpure hle
  exact ⟨ts1 ++ extraConstraints, hts1⟩

private theorem convertT_tWalkstar_app
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (ts : List InferT) (tc : Nat) :
    convertT (tWalkstar s (.app ts tc)) =
      .app (ts.map (fun x => convertT (tWalkstar s x))) tc := by
  rw [(tWalkstarEqn1 s 0 ts tc hw).2]
  rw [convertTEqn.2]
  simp only [List.map_map, Function.comp_def]

private theorem convertT_appNil
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) (n : Nat) :
    convertT (tWalkstar s (.app [] n)) = .app [] n := by
  rw [convertT_tWalkstar_app s hw [] n]
  simp

private theorem typeOf_eq_app_tNumOf (p : PrimType) :
    typeOf p = .app [] (Core.tNumOf p) := by
  cases p with
  | boolT => rfl
  | intT => rfl
  | charT => rfl
  | strT => rfl
  | wordT w =>
    cases w with
    | w8 => rfl
    | w64 => rfl
  | float64T => rfl

private def WfsRel (s s' : InferState) : Prop :=
  tWfs s.subst → tWfs s'.subst

private theorem wfsStep : InferStep WfsRel where
  refl := by
    intro s h
    exact h
  trans := by
    intro a b c h1 h2 h
    exact h2 (h1 h)
  fresh := by
    intro s h
    simpa [WfsRel] using h
  unify := by
    intro s t1 t2 m hm h
    exact tUnifyWfs s.subst t1 t2 m ⟨h, hm⟩

private theorem constrainOpWfs (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) (t : InferT) (st' : InferState)
    (h : constrainOpModel l op ts st = (.success t, st')) :
    tWfs st.subst → tWfs st'.subst :=
  keepsConstrainOpModel wfsStep l op ts st t st' h

private inductive UnifyChain : HolFiniteMapExact Nat InferT →
    List (InferT × InferT × HolFiniteMapExact Nat InferT) →
    HolFiniteMapExact Nat InferT → Prop where
  | nil (s : HolFiniteMapExact Nat InferT) : UnifyChain s [] s
  | cons {s0 s1 sf : HolFiniteMapExact Nat InferT}
      {a b : InferT}
      {rest : List (InferT × InferT × HolFiniteMapExact Nat InferT)}
      (huni : tUnifyModel s0 a b = some s1)
      (hrest : UnifyChain s1 rest sf) : UnifyChain s0 ((a, b, s1) :: rest) sf

private theorem walkEqOfUnifyCompletion
    (s0 s1 s : HolFiniteMapExact Nat InferT) (a b : InferT)
    (ts : List (InferT × InferT)) (n nextUvar : Nat)
    (hw : tWfs s0) (huni : tUnifyModel s0 a b = some s1)
    (hsub : subCompletion n nextUvar s1 ts s) :
    tWalkstar s a = tWalkstar s b := by
  have hw1 : tWfs s1 := tUnifyWfs s0 a b s1 ⟨hw, huni⟩
  have heq : tWalkstar s1 a = tWalkstar s1 b :=
    tUnifyApply s0 s1 a b ⟨hw, huni⟩
  exact subCompletionApply n nextUvar s1 ts s a b ⟨hw1, heq, hsub⟩

private theorem unifyChainSound
    (s0 sf s : HolFiniteMapExact Nat InferT)
    (steps : List (InferT × InferT × HolFiniteMapExact Nat InferT))
    (ts : List (InferT × InferT)) (n nextUvar : Nat)
    (hw : tWfs s0) (hchain : UnifyChain s0 steps sf)
    (hsub : subCompletion n nextUvar sf ts s) :
    tWfs sf ∧
      (∀ p ∈ steps, tWalkstar s p.1 = tWalkstar s p.2.1) ∧
      subCompletion n nextUvar s0
        ((steps.map (fun p => (p.1, p.2.1))) ++ ts) s := by
  induction hchain generalizing ts with
  | nil s =>
    refine ⟨hw, ?_, ?_⟩
    · intro p hp
      simp at hp
    · simpa using hsub
  | @cons s0 s1 sf a b rest huni hrest ih =>
    have hw1 : tWfs s1 := tUnifyWfs s0 a b s1 ⟨hw, huni⟩
    obtain ⟨hwF, heqs, hsub1⟩ := ih ts hw1 hsub
    have hpre := subCompletionUnify2 a b s0
      (rest.map (fun q => (q.1, q.2.1)) ++ ts) s1 n s nextUvar ⟨huni, hsub1⟩
    refine ⟨hwF, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact walkEqOfUnifyCompletion s0 s1 s a b
          (rest.map (fun q => (q.1, q.2.1)) ++ ts) n nextUvar hw huni hsub1
      · exact heqs p hp
    · simpa [List.map_cons, List.cons_append] using hpre

private theorem chainFacts
    (s0 sf s : HolFiniteMapExact Nat InferT)
    (steps : List (InferT × InferT × HolFiniteMapExact Nat InferT))
    (c : List (InferT × InferT)) (n nextUvar : Nat)
    (hw : tWfs s0) (hchain : UnifyChain s0 steps sf)
    (hsub : subCompletion n nextUvar sf c s) :
    tWfs s ∧ ∀ p ∈ steps, tWalkstar s p.1 = tWalkstar s p.2.1 := by
  obtain ⟨hwF, heqs, _⟩ :=
    unifyChainSound s0 sf s steps c n nextUvar hw hchain hsub
  exact ⟨subCompletionWfs n nextUvar sf c s ⟨hwF, hsub⟩, heqs⟩

private theorem subCompletionPrependPure
    (s1 s2 s : HolFiniteMapExact Nat InferT)
    (ts extra : List (InferT × InferT)) (n nextUvar : Nat)
    (hpure : pureAddConstraints s1 ts s2)
    (hsub : subCompletion n nextUvar s2 extra s) :
    subCompletion n nextUvar s1 (ts ++ extra) s := by
  unfold subCompletion at hsub ⊢
  rcases hsub with ⟨hpure2, hcov, hcheck⟩
  exact ⟨(pureAddConstraintsAppend s1 ts s extra).2 ⟨s2, hpure, hpure2⟩,
    hcov, hcheck⟩

private theorem pureAddConstraints_zip_replicate_walk
    (ts : List InferT) (a : InferT)
    (s1 s2 s : HolFiniteMapExact Nat InferT)
    (c : List (InferT × InferT)) (n nextUvar : Nat)
    (hw : tWfs s1)
    (hpure : pureAddConstraints s1
      (ts.zip (List.replicate ts.length a)) s2)
    (hsub : subCompletion n nextUvar s2 c s) :
    ∀ x ∈ ts, tWalkstar s x = tWalkstar s a := by
  have hw2 : tWfs s2 := pureAddConstraintsWfs s1 _ s2 ⟨hpure, hw⟩
  have hzipEq := pureAddConstraintsApply s1
    (ts.zip (List.replicate ts.length a)) s2 ⟨hw, hpure⟩
  have hzipEq' :
      ((ts.zip (List.replicate ts.length a)).map Prod.fst).map (tWalkstar s2) =
        ((ts.zip (List.replicate ts.length a)).map Prod.snd).map (tWalkstar s2) := by
    simpa [List.map_map, Function.comp_def] using hzipEq
  have hlist := subCompletionApplyList n nextUvar s2 c s
    ((ts.zip (List.replicate ts.length a)).map Prod.fst)
    ((ts.zip (List.replicate ts.length a)).map Prod.snd)
    ⟨hw2, hzipEq', hsub⟩
  rw [List.map_fst_zip (by simp), List.map_snd_zip (by simp)] at hlist
  intro x hx
  have hxmap : tWalkstar s x ∈ ts.map (tWalkstar s) :=
    List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hlist, List.map_replicate] at hxmap
  simp only [List.mem_replicate] at hxmap
  rcases hxmap with ⟨_, hxEq⟩
  exact hxEq

private theorem convEqAppNilOfStep
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (a : InferT) (n : Nat)
    (h : tWalkstar s a = tWalkstar s (.app [] n)) :
    convertT (tWalkstar s a) = .app [] n := by
  rw [h, convertT_appNil s hw n]

private theorem convEqAppOfStep
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (a : InferT) (args : List InferT) (tc : Nat)
    (h : tWalkstar s a = tWalkstar s (.app args tc)) :
    convertT (tWalkstar s a) =
      .app (args.map (fun x => convertT (tWalkstar s x))) tc := by
  rw [h, convertT_tWalkstar_app s hw args tc]

private theorem convEqResultNil
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (t : InferT) (n : Nat) (ht : .app [] n = t) :
    convertT (tWalkstar s t) = .app [] n := by
  rw [← ht, convertT_appNil s hw n]

private theorem convEqResultApp
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (t : InferT) (args : List InferT) (tc : Nat)
    (ht : .app args tc = t) :
    convertT (tWalkstar s t) =
      .app (args.map (fun x => convertT (tWalkstar s x))) tc := by
  rw [← ht, convertT_tWalkstar_app s hw args tc]

private theorem tWfsFreshStateSubst
    (st st'' : InferState) (v : InferT)
    (hfresh : freshUvar (ε := Option Locs × MlString) st = (.success v, st''))
    (hw : tWfs st.subst) : tWfs st''.subst := by
  rcases (freshUvarSuccess st v st'').mp hfresh with ⟨_, rfl⟩
  simpa using hw

/-- The canonical map parameter witness for `constrain_op_sound`'s final map. -/
theorem holFmapAsFiniteSupportParamWitness_constrainOpSound_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `constrain_op_sound`: a successful primitive-operator constraint
with a well-formed initial substitution yields a declaratively well-typed
operator application after completion. The constraint-unification model uses
`tUnifyModel` and `tWalkstar` equal to HOL's definitions for well-formed
substitutions only. This theorem carries HOL's `t_wfs st.subst` premise and
completion implies well-formedness of the final `s`. -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "constrain_op_sound"
  (fmap_as_finite_support_parameters := [s])]
theorem constrainOpSound (st : InferState) (tenv : TenvValExp)
    (st' : InferState) (c : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (l : LocErrInfo) (op : Op)
    (ts : List InferT) (t : InferT)
    (h : tWfs st.subst ∧
      subCompletion (numTvs tenv) st'.nextUvar st'.subst c s ∧
      constrainOpModel l op ts st = (.success t, st')) :
    typeOp op (ts.map (fun x => convertT (tWalkstar s x)))
      (convertT (tWalkstar s t)) := by
  rcases h with ⟨hw, hsub, hrun⟩
  have hall := (constrainOpSuccess l op ts st t st').mp hrun
  rcases hall with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨a, p, hop, hrunA⟩
    subst op
    cases hsupp : TypeSystemHOL.supportedArith a p with
    | none =>
      simp [hsupp, failwith] at hrunA
    | some arity =>
      by_cases hlen : ts.length = arity
      · have hne : ¬ (ts.length ≠ arity) := by omega
        simp only [hsupp, List.length_replicate, hne, ↓reduceIte] at hrunA
        rw [bindSuccess] at hrunA
        rcases hrunA with ⟨u, st1, hadd, hret⟩
        rw [retSuccess] at hret
        rcases hret with ⟨hresEq, hstEq⟩
        subst st1
        rw [addConstraintsSuccess] at hadd
        rcases hadd with ⟨_, _, _, _, hpure⟩
        have hpure' : pureAddConstraints st.subst
            (ts.zip (List.replicate ts.length (.app [] (Core.tNumOf p))))
            st'.subst := by
          simpa [← hlen] using hpure
        have hwF : tWfs st'.subst :=
          pureAddConstraintsWfs st.subst _ st'.subst ⟨hpure', hw⟩
        have hwS : tWfs s :=
          subCompletionWfs (numTvs tenv) st'.nextUvar st'.subst c s ⟨hwF, hsub⟩
        have hall := pureAddConstraints_zip_replicate_walk ts
          (.app [] (Core.tNumOf p)) st.subst st'.subst s c
          (numTvs tenv) st'.nextUvar hw hpure' hsub
        have hArgConv : ∀ x ∈ ts,
            convertT (tWalkstar s x) = typeOf p := by
          intro x hx
          rw [hall x hx, convertT_appNil s hwS (Core.tNumOf p),
            ← typeOf_eq_app_tNumOf p]
        have hresConv : convertT (tWalkstar s t) = typeOf p := by
          rw [← hresEq, convertT_appNil s hwS (Core.tNumOf p),
            ← typeOf_eq_app_tNumOf p]
        have hsupp' : TypeSystemHOL.supportedArith a p = some
            (ts.map (fun x => convertT (tWalkstar s x))).length := by
          rw [List.length_map, hlen]
          exact hsupp
        simp only [typeOp]
        refine ⟨?_, hresConv, hsupp'⟩
        intro arg harg
        rw [List.mem_map] at harg
        rcases harg with ⟨x, hx, rfl⟩
        exact hArgConv x hx
      · simp [hsupp, hlen, failwith] at hrunA
  · rcases h with ⟨p, p0, t1, s1, hop, hsupp, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, .app [] (Core.tNumOf p), s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have hconv1 : convertT (tWalkstar s t1) = .app [] (Core.tNumOf p) := by
      have h1 := congrArg convertT
        (heqs (t1, .app [] (Core.tNumOf p), s1) (by simp))
      rw [convertT_appNil s hwS (Core.tNumOf p)] at h1
      exact h1
    have hconvT : convertT (tWalkstar s t) = .app [] (Core.tNumOf p0) := by
      rw [← hv, convertT_appNil s hwS (Core.tNumOf p0)]
    have htype1 : convertT (tWalkstar s t1) = typeOf p := by
      rw [hconv1, ← typeOf_eq_app_tNumOf p]
    have htypeT : convertT (tWalkstar s t) = typeOf p0 := by
      rw [hconvT, ← typeOf_eq_app_tNumOf p0]
    have hsupp' : supportedConversion p p0 = true := by
      simpa using hsupp
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨htype1, htypeT, hsupp'⟩
  · rcases h with ⟨w, sh, n, t1, s1, hop, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, t, s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have h12 : convertT (tWalkstar s t1) = convertT (tWalkstar s t) :=
      congrArg convertT (heqs (t1, t, s1) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] (Core.wordTc w) :=
      convEqResultNil s hwS t (Core.wordTc w) hv
    cases w with
    | w8 =>
      have h1 : convertT (tWalkstar s t1) = Tword8 := by
        rw [h12, hres]
        simp [Core.wordTc, Tword8, Tword8Num]
      have h2 : convertT (tWalkstar s t) = Tword8 := by
        rw [hres]
        simp [Core.wordTc, Tword8, Tword8Num]
      simp only [List.map_cons, List.map_nil, typeOp]
      exact ⟨h1, h2⟩
    | w64 =>
      have h1 : convertT (tWalkstar s t1) = Tword64 := by
        rw [h12, hres]
        simp [Core.wordTc, Tword64, Tword64Num]
      have h2 : convertT (tWalkstar s t) = Tword64 := by
        rw [hres]
        simp [Core.wordTc, Tword64, Tword64Num]
      simp only [List.map_cons, List.map_nil, typeOp]
      exact ⟨h1, h2⟩
  · rcases h with ⟨t1, t2, s1, hop, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, t2, s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have h12 := congrArg convertT (heqs (t1, t2, s1) (by simp))
    have hres := convEqResultNil s hwS t 1 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨h12, hres⟩
  · rcases h with ⟨test0, p, t1, s1, t1', s2, hop, hsupp, hts,
        huni1, huni2, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s2 s
      [(t1, .app [] (Core.tNumOf p), s1),
        (t1', .app [] (Core.tNumOf p), s2)] c (numTvs tenv)
      st'.nextUvar hw (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] (Core.tNumOf p) :=
      convEqAppNilOfStep s hwS t1 (Core.tNumOf p)
        (heqs (t1, .app [] (Core.tNumOf p), s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] (Core.tNumOf p) :=
      convEqAppNilOfStep s hwS t1' (Core.tNumOf p)
        (heqs (t1', .app [] (Core.tNumOf p), s2) (by simp))
    have htype1 : convertT (tWalkstar s t1) = typeOf p := by
      rw [hc1, ← typeOf_eq_app_tNumOf p]
    have htype2 : convertT (tWalkstar s t1') = typeOf p := by
      rw [hc2, ← typeOf_eq_app_tNumOf p]
    have hres : convertT (tWalkstar s t) = .app [] 1 :=
      convEqResultNil s hwS t 1 hv
    have hsupp' : supportedTest test0 p = true := by
      simpa using hsupp
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨htype1.trans htype2.symm, hres, htype1, hsupp'⟩
  · rcases h with ⟨t1, t2, st'', s1, hop, hts, hfresh, huni, hst'⟩
    subst op
    subst ts
    have hwSt'' : tWfs st''.subst :=
      tWfsFreshStateSubst st st'' t hfresh hw
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st''.subst s1 s
      [(t1, .app [t2, t] 4, s1)] c (numTvs tenv) st'.nextUvar hwSt''
      (.cons huni (.nil s1)) hsubF
    have hconv : convertT (tWalkstar s t1) =
        .app [convertT (tWalkstar s t2), convertT (tWalkstar s t)] 4 := by
      have h := heqs (t1, .app [t2, t] 4, s1) (by simp)
      have hc := convEqAppOfStep s hwS t1 [t2, t] 4 h
      simpa using hc
    simp only [List.map_cons, List.map_nil, typeOp]
    simpa [Tfn, TfnNum] using hconv
  · rcases h with ⟨t1, t2, s1, hop, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, .app [t2] 7, s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have hconv1 : convertT (tWalkstar s t1) =
        .app [convertT (tWalkstar s t2)] 7 := by
      have h := heqs (t1, .app [t2] 7, s1) (by simp)
      have hc := convEqAppOfStep s hwS t1 [t2] 7 h
      simpa using hc
    have hres : convertT (tWalkstar s t) = .app [] 9 :=
      convEqResultNil s hwS t 9 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨by simpa [Tref, TrefNum] using hconv1,
      by simpa [Ttup, TtupNum] using hres⟩
  · rcases h with ⟨t0, hop, hts, hv, hst⟩
    subst op
    subst ts
    have hwF : tWfs st'.subst := by
      simpa [← hst] using hw
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenv) st'.nextUvar st'.subst c s ⟨hwF, hsub⟩
    have hres : convertT (tWalkstar s t) =
        Tref (convertT (tWalkstar s t0)) := by
      rw [← hv, convertT_tWalkstar_app s hwS [t0] 7]
      simp [Tref, TrefNum]
    simp only [List.map_cons, List.map_nil, typeOp]
    exact hres
  · rcases h with ⟨t1, st'', s1, hop, hts, hfresh, huni, hst'⟩
    subst op
    subst ts
    have hwSt'' : tWfs st''.subst :=
      tWfsFreshStateSubst st st'' t hfresh hw
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st''.subst s1 s
      [(t1, .app [t] 7, s1)] c (numTvs tenv) st'.nextUvar hwSt''
      (.cons huni (.nil s1)) hsubF
    have hconv1 : convertT (tWalkstar s t1) =
        .app [convertT (tWalkstar s t)] 7 := by
      have h := heqs (t1, .app [t] 7, s1) (by simp)
      have hc := convEqAppOfStep s hwS t1 [t] 7 h
      simpa using hc
    simp only [List.map_cons, List.map_nil, typeOp]
    simpa [Tref, TrefNum] using hconv1
  · rcases h with ⟨t1, s1, t1', s2, hop, hts, huni1, huni2, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s2 s
      [(t1, .app [] 5, s1), (t1', .app [] 12, s2)] c (numTvs tenv)
      st'.nextUvar hw (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 5 :=
      convEqAppNilOfStep s hwS t1 5
        (heqs (t1, .app [] 5, s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] 12 :=
      convEqAppNilOfStep s hwS t1' 12
        (heqs (t1', .app [] 12, s2) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 13 :=
      convEqResultNil s hwS t 13 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hres⟩
  · rcases h with ⟨t1, s1, t1', s2, hop, hts, huni1, huni2, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s2 s
      [(t1, .app [] 13, s1), (t1', .app [] 5, s2)] c (numTvs tenv)
      st'.nextUvar hw (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 13 :=
      convEqAppNilOfStep s hwS t1 13
        (heqs (t1, .app [] 13, s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1' 5
        (heqs (t1', .app [] 5, s2) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 12 :=
      convEqResultNil s hwS t 12 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hres⟩
  · rcases h with ⟨t1, s1, hop, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, .app [] 13, s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 13 :=
      convEqAppNilOfStep s hwS t1 13
        (heqs (t1, .app [] 13, s1) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 5 :=
      convEqResultNil s hwS t 5 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hres⟩
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, hop, hts,
        huni1, huni2, huni3, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s3 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s3 s
      [(t1, .app [] 13, s1), (t1', .app [] 5, s2),
        (t1'', .app [] 12, s3)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni1 (.cons huni2 (.cons huni3 (.nil s3)))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 13 :=
      convEqAppNilOfStep s hwS t1 13
        (heqs (t1, .app [] 13, s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1' 5
        (heqs (t1', .app [] 5, s2) (by simp))
    have hc3 : convertT (tWalkstar s t1'') = .app [] 12 :=
      convEqAppNilOfStep s hwS t1'' 12
        (heqs (t1'', .app [] 12, s3) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 9 :=
      convEqResultNil s hwS t 9 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hc3, hres⟩
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, hop, hts,
        huni1, huni2, huni3, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s3 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s3 s
      [(t1, t, s1), (t1', .app [] 5, s2),
        (t1'', .app [] 5, s3)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni1 (.cons huni2 (.cons huni3 (.nil s3)))) hsubF
    have hres : convertT (tWalkstar s t) = .app [] 8 :=
      convEqResultNil s hwS t 8 hv
    have hc1 : convertT (tWalkstar s t1) = .app [] 8 := by
      have h := congrArg convertT (heqs (t1, t, s1) (by simp))
      rw [hres] at h
      exact h
    have hc2 : convertT (tWalkstar s t1') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1' 5
        (heqs (t1', .app [] 5, s2) (by simp))
    have hc3 : convertT (tWalkstar s t1'') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1'' 5
        (heqs (t1'', .app [] 5, s3) (by simp))
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hc3, hres⟩
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, t1_4, s4, t1_5, s5,
        hop, hts, huni1, huni2, huni3, huni4, huni5, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s5 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s5 s
      [(t1, .app [] 8, s1), (t1', .app [] 5, s2),
        (t1'', .app [] 5, s3), (t1_4, .app [] 13, s4),
        (t1_5, .app [] 5, s5)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni1 (.cons huni2 (.cons huni3
        (.cons huni4 (.cons huni5 (.nil s5)))))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 8 :=
      convEqAppNilOfStep s hwS t1 8
        (heqs (t1, .app [] 8, s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1' 5
        (heqs (t1', .app [] 5, s2) (by simp))
    have hc3 : convertT (tWalkstar s t1'') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1'' 5
        (heqs (t1'', .app [] 5, s3) (by simp))
    have hc4 : convertT (tWalkstar s t1_4) = .app [] 13 :=
      convEqAppNilOfStep s hwS t1_4 13
        (heqs (t1_4, .app [] 13, s4) (by simp))
    have hc5 : convertT (tWalkstar s t1_5) = .app [] 5 :=
      convEqAppNilOfStep s hwS t1_5 5
        (heqs (t1_5, .app [] 5, s5) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 9 :=
      convEqResultNil s hwS t 9 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hc3, hc4, hc5, hres⟩
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, hop, hts,
        huni1, huni2, huni3, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s3 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s3 s
      [(t1, .app [] 13, s1), (t1', .app [] 5, s2),
        (t1'', .app [] 5, s3)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni1 (.cons huni2 (.cons huni3 (.nil s3)))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 13 :=
      convEqAppNilOfStep s hwS t1 13
        (heqs (t1, .app [] 13, s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1' 5
        (heqs (t1', .app [] 5, s2) (by simp))
    have hc3 : convertT (tWalkstar s t1'') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1'' 5
        (heqs (t1'', .app [] 5, s3) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 8 :=
      convEqResultNil s hwS t 8 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hc3, hres⟩
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, t1_4, s4, t1_5, s5,
        hop, hts, huni1, huni2, huni3, huni4, huni5, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s5 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s5 s
      [(t1, .app [] 13, s1), (t1', .app [] 5, s2),
        (t1'', .app [] 5, s3), (t1_4, .app [] 13, s4),
        (t1_5, .app [] 5, s5)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni1 (.cons huni2 (.cons huni3
        (.cons huni4 (.cons huni5 (.nil s5)))))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 13 :=
      convEqAppNilOfStep s hwS t1 13
        (heqs (t1, .app [] 13, s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1' 5
        (heqs (t1', .app [] 5, s2) (by simp))
    have hc3 : convertT (tWalkstar s t1'') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1'' 5
        (heqs (t1'', .app [] 5, s3) (by simp))
    have hc4 : convertT (tWalkstar s t1_4) = .app [] 13 :=
      convEqAppNilOfStep s hwS t1_4 13
        (heqs (t1_4, .app [] 13, s4) (by simp))
    have hc5 : convertT (tWalkstar s t1_5) = .app [] 5 :=
      convEqAppNilOfStep s hwS t1_5 5
        (heqs (t1_5, .app [] 5, s5) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 9 :=
      convEqResultNil s hwS t 9 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hc3, hc4, hc5, hres⟩
  · rcases h with ⟨t1, s1, hop, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, .app [.app [] 2] 6, s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have hchar : convertT (tWalkstar s (.app [] 2)) = .app [] 2 :=
      convertT_appNil s hwS 2
    have hconv1 : convertT (tWalkstar s t1) = Tlist Tchar := by
      have h := heqs (t1, .app [.app [] 2] 6, s1) (by simp)
      have hc := convEqAppOfStep s hwS t1 [.app [] 2] 6 h
      simp only [List.map_cons, List.map_nil] at hc
      rw [hchar] at hc
      simpa [Tlist, TlistNum, Tchar, TcharNum] using hc
    have hres : convertT (tWalkstar s t) = .app [] 8 :=
      convEqResultNil s hwS t 8 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hconv1, hres⟩
  · rcases h with ⟨t1, s1, hop, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, .app [] 8, s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 8 :=
      convEqAppNilOfStep s hwS t1 8
        (heqs (t1, .app [] 8, s1) (by simp))
    have hchar : convertT (tWalkstar s (.app [] 2)) = .app [] 2 :=
      convertT_appNil s hwS 2
    have hres : convertT (tWalkstar s t) = Tlist Tchar := by
      have h := convEqResultApp s hwS t [.app [] 2] 6 hv
      simp only [List.map_cons, List.map_nil] at h
      rw [hchar] at h
      simpa [Tlist, TlistNum, Tchar, TcharNum] using h
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hres⟩
  · rcases h with ⟨t1, s1, t1', s2, hop, hts, huni1, huni2, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s2 s
      [(t1, .app [] 8, s1), (t1', .app [] 5, s2)] c (numTvs tenv)
      st'.nextUvar hw (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 8 :=
      convEqAppNilOfStep s hwS t1 8
        (heqs (t1, .app [] 8, s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1' 5
        (heqs (t1', .app [] 5, s2) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 2 :=
      convEqResultNil s hwS t 2 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hres⟩
  · rcases h with ⟨t1, s1, hop, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, .app [] 8, s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 8 :=
      convEqAppNilOfStep s hwS t1 8
        (heqs (t1, .app [] 8, s1) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 5 :=
      convEqResultNil s hwS t 5 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hres⟩
  · rcases h with ⟨t1, s1, hop, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, .app [t] 6, s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have hres : convertT (tWalkstar s t) = .app [] 8 :=
      convEqResultNil s hwS t 8 hv
    have hc1 : convertT (tWalkstar s t1) = Tlist Tstring := by
      have h := convEqAppOfStep s hwS t1 [t] 6
        (heqs (t1, .app [t] 6, s1) (by simp))
      simp only [List.map_cons, List.map_nil] at h
      rw [hres] at h
      simpa [Tlist, TlistNum, Tstring, TstringNum] using h
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hres⟩
  · rcases h with ⟨t1, uvar, st'', s1, hop, hts, hfresh, huni, hst', hv⟩
    subst op
    subst ts
    have hwSt'' : tWfs st''.subst :=
      tWfsFreshStateSubst st st'' uvar hfresh hw
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st''.subst s1 s
      [(t1, .app [uvar] 6, s1)] c (numTvs tenv) st'.nextUvar hwSt''
      (.cons huni (.nil s1)) hsubF
    have hc1 := convEqAppOfStep s hwS t1 [uvar] 6
      (heqs (t1, .app [uvar] 6, s1) (by simp))
    have hres := convEqResultApp s hwS t [uvar] 10 hv
    simp only [List.map_cons, List.map_nil] at hc1 hres
    simp only [List.map_cons, List.map_nil]
    rw [hc1, hres]
    simp only [typeOp]
    exact ⟨trivial, trivial⟩
  · rcases h with ⟨t1, t2, st'', s1, s2, hop, hts, hfresh,
        huni1, huni2, hst'⟩
    subst op
    subst ts
    have hwSt'' : tWfs st''.subst :=
      tWfsFreshStateSubst st st'' t hfresh hw
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st''.subst s2 s
      [(t1, .app [t] 10, s1), (t2, .app [] 5, s2)] c (numTvs tenv)
      st'.nextUvar hwSt'' (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [convertT (tWalkstar s t)] 10 := by
      have h := heqs (t1, .app [t] 10, s1) (by simp)
      have hc := convEqAppOfStep s hwS t1 [t] 10 h
      simpa using hc
    have hc2 : convertT (tWalkstar s t2) = .app [] 5 :=
      convEqAppNilOfStep s hwS t2 5
        (heqs (t2, .app [] 5, s2) (by simp))
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc2, hc1.symm⟩
  · rcases h with ⟨t1, uvar, st'', s1, hop, hts, hfresh, huni, hst', hv⟩
    subst op
    subst ts
    have hwSt'' : tWfs st''.subst :=
      tWfsFreshStateSubst st st'' uvar hfresh hw
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st''.subst s1 s
      [(t1, .app [uvar] 10, s1)] c (numTvs tenv) st'.nextUvar hwSt''
      (.cons huni (.nil s1)) hsubF
    have hc1 := convEqAppOfStep s hwS t1 [uvar] 10
      (heqs (t1, .app [uvar] 10, s1) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 5 :=
      convEqResultNil s hwS t 5 hv
    simp only [List.map_cons, List.map_nil] at hc1
    simp only [List.map_cons, List.map_nil]
    rw [hc1]
    simp only [typeOp]
    exact ⟨trivial, hres⟩
  · rcases h with ⟨t1, t2, s1, hop, hts, huni, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s1 s
      [(t1, .app [] 5, s1)] c (numTvs tenv) st'.nextUvar hw
      (.cons huni (.nil s1)) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 5 :=
      convEqAppNilOfStep s hwS t1 5
        (heqs (t1, .app [] 5, s1) (by simp))
    have hres := convEqResultApp s hwS t [t2] 0 hv
    simp only [List.map_cons, List.map_nil] at hres
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hres⟩
  · rcases h with ⟨t1, uvar, st'', s1, hop, hts, hfresh, huni, hst', hv⟩
    subst op
    subst ts
    have hwSt'' : tWfs st''.subst :=
      tWfsFreshStateSubst st st'' uvar hfresh hw
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st''.subst s1 s
      [(t1, .app [] 9, s1)] c (numTvs tenv) st'.nextUvar hwSt''
      (.cons huni (.nil s1)) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 9 :=
      convEqAppNilOfStep s hwS t1 9
        (heqs (t1, .app [] 9, s1) (by simp))
    have hres := convEqResultApp s hwS t [uvar] 0 hv
    simp only [List.map_cons, List.map_nil] at hres
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, ⟨convertT (tWalkstar s uvar), hres⟩⟩
  · rcases h with ⟨t1, t2, st'', s1, s2, hop, hts, hfresh,
        huni1, huni2, hst'⟩
    subst op
    subst ts
    have hwSt'' : tWfs st''.subst :=
      tWfsFreshStateSubst st st'' t hfresh hw
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st''.subst s2 s
      [(t1, .app [t] 0, s1), (t2, .app [] 5, s2)] c (numTvs tenv)
      st'.nextUvar hwSt'' (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [convertT (tWalkstar s t)] 0 := by
      have h := heqs (t1, .app [t] 0, s1) (by simp)
      have hc := convEqAppOfStep s hwS t1 [t] 0 h
      simpa using hc
    have hc2 : convertT (tWalkstar s t2) = .app [] 5 :=
      convEqAppNilOfStep s hwS t2 5
        (heqs (t2, .app [] 5, s2) (by simp))
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc2, hc1.symm⟩
  · rcases h with ⟨t1, uvar, st'', s1, hop, hts, hfresh, huni, hst', hv⟩
    subst op
    subst ts
    have hwSt'' : tWfs st''.subst :=
      tWfsFreshStateSubst st st'' uvar hfresh hw
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s1 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st''.subst s1 s
      [(t1, .app [uvar] 0, s1)] c (numTvs tenv) st'.nextUvar hwSt''
      (.cons huni (.nil s1)) hsubF
    have hc1 := convEqAppOfStep s hwS t1 [uvar] 0
      (heqs (t1, .app [uvar] 0, s1) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 5 :=
      convEqResultNil s hwS t 5 hv
    simp only [List.map_cons, List.map_nil] at hc1
    simp only [List.map_cons, List.map_nil]
    rw [hc1]
    simp only [typeOp]
    exact ⟨trivial, hres⟩
  · rcases h with ⟨t1, t2, t3, s1, s2, hop, hts,
        huni1, huni2, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s2 s
      [(t1, .app [t3] 0, s1), (t2, .app [] 5, s2)] c (numTvs tenv)
      st'.nextUvar hw (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) =
        .app [convertT (tWalkstar s t3)] 0 := by
      have h := heqs (t1, .app [t3] 0, s1) (by simp)
      have hc := convEqAppOfStep s hwS t1 [t3] 0 h
      simpa using hc
    have hc2 : convertT (tWalkstar s t2) = .app [] 5 :=
      convEqAppNilOfStep s hwS t2 5
        (heqs (t2, .app [] 5, s2) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 9 :=
      convEqResultNil s hwS t 9 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hres⟩
  · rcases h with ⟨t1, t2, uvar, st'', s1, s2, hop, hts, hfresh,
        huni1, huni2, hst', hv⟩
    subst op
    subst ts
    have hwSt'' : tWfs st''.subst :=
      tWfsFreshStateSubst st st'' uvar hfresh hw
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st''.subst s2 s
      [(t1, t, s1), (t2, t, s2)] c (numTvs tenv) st'.nextUvar hwSt''
      (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) = convertT (tWalkstar s t) :=
      congrArg convertT (heqs (t1, t, s1) (by simp))
    have hc2 : convertT (tWalkstar s t2) = convertT (tWalkstar s t) :=
      congrArg convertT (heqs (t2, t, s2) (by simp))
    have hres := convEqResultApp s hwS t [uvar] 6 hv
    simp only [List.map_cons, List.map_nil] at hres
    have h1 : convertT (tWalkstar s t1) = .app [convertT (tWalkstar s uvar)] 6 :=
      hc1.trans hres
    have h2 : convertT (tWalkstar s t2) = .app [convertT (tWalkstar s uvar)] 6 :=
      hc2.trans hres
    simp only [List.map_cons, List.map_nil]
    rw [h1]
    simp only [typeOp]
    exact ⟨trivial, h2, hc2.symm⟩
  · rcases h with ⟨t1, s1, t1', s2, hop, hts, huni1, huni2, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s2 s
      [(t1, .app [] 5, s1), (t1', .app [] 5, s2)] c (numTvs tenv)
      st'.nextUvar hw (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 5 :=
      convEqAppNilOfStep s hwS t1 5
        (heqs (t1, .app [] 5, s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] 5 :=
      convEqAppNilOfStep s hwS t1' 5
        (heqs (t1', .app [] 5, s2) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 9 :=
      convEqResultNil s hwS t 9 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hres⟩
  · rcases h with ⟨m, t1, s1, t1', s2, hop, hts,
        huni1, huni2, hst', hv⟩
    subst op
    subst ts
    have hsubF : subCompletion (numTvs tenv) st'.nextUvar s2 c s := by
      simpa [hst'] using hsub
    obtain ⟨hwS, heqs⟩ := chainFacts st.subst s2 s
      [(t1, .app [] 8, s1), (t1', .app [] 13, s2)] c (numTvs tenv)
      st'.nextUvar hw (.cons huni1 (.cons huni2 (.nil s2))) hsubF
    have hc1 : convertT (tWalkstar s t1) = .app [] 8 :=
      convEqAppNilOfStep s hwS t1 8
        (heqs (t1, .app [] 8, s1) (by simp))
    have hc2 : convertT (tWalkstar s t1') = .app [] 13 :=
      convEqAppNilOfStep s hwS t1' 13
        (heqs (t1', .app [] 13, s2) (by simp))
    have hres : convertT (tWalkstar s t) = .app [] 9 :=
      convEqResultNil s hwS t 9 hv
    simp only [List.map_cons, List.map_nil, typeOp]
    exact ⟨hc1, hc2, hres⟩

end Flapjack.Compiler.Inference.InferESound
