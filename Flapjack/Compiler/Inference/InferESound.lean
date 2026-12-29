module

public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.Infer.Pattern
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Translator.Monadic.MonadBase

@[expose] public section

/-! Soundness prerequisites for expression inference, starting with the
constraint-completion lemmas of `infer_eSoundScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferESound
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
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

end Flapjack.Compiler.Inference.InferESound
