module

public meta import Lean
public import Flapjack.Compiler.Inference.EnvRel
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.Infer.Pattern
public import Flapjack.Compiler.Inference.Infer.Primitive
public import Flapjack.Compiler.Inference.Infer.Core
public import Flapjack.Compiler.Inference.Infer.DeBruijn
public import Flapjack.Compiler.Inference.InferProps.ClosedSubst
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferProps.TypeSubstWalkstar
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.Unify.Walkstar.Idempotent
public import Flapjack.Compiler.Inference.EnvRel.NamedSubst
public import Flapjack.TypeSysProps.Abbrev
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSoundInvariants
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
  Flapjack.Compiler.Inference.InferProps.TypeSubstWalkstar
  Flapjack.Compiler.Inference.Unify
  Flapjack.TypeSoundInvariants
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

private theorem tWfs_step_unify {s0 s1 : HolFiniteMapExact Nat InferT}
    {a b : InferT} (hw : tWfs s0)
    (huni : tUnifyModel s0 a b = some s1) : tWfs s1 :=
  tUnifyWfs s0 a b s1 ⟨hw, huni⟩

private theorem completionStep {s0 s1 s : HolFiniteMapExact Nat InferT}
    {a b : InferT} {c : List (InferT × InferT)} {n u : Nat}
    (hw : tWfs s0) (huni : tUnifyModel s0 a b = some s1)
    (hsub : subCompletion n u s1 c s) :
    convertT (tWalkstar s a) = convertT (tWalkstar s b) ∧
      ∃ c', subCompletion n u s0 c' s := by
  have hw1 : tWfs s1 := tUnifyWfs s0 a b s1 ⟨hw, huni⟩
  have heq : tWalkstar s1 a = tWalkstar s1 b :=
    tUnifyApply s0 s1 a b ⟨hw, huni⟩
  have hwalk : tWalkstar s a = tWalkstar s b :=
    subCompletionApply n u s1 c s a b ⟨hw1, heq, hsub⟩
  refine ⟨congrArg convertT hwalk, ?_⟩
  refine ⟨(a, b) :: c, ?_⟩
  exact subCompletionUnify2 a b s0 c s1 n s u ⟨huni, hsub⟩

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

local macro "op_sound" n:num : tactic => do
  let sI := Lean.mkIdent `s
  let tenvI := Lean.mkIdent `tenv
  let stI := Lean.mkIdent `st
  let st'I := Lean.mkIdent `st'
  let cI := Lean.mkIdent `c
  let lI := Lean.mkIdent `l
  let opI := Lean.mkIdent `op
  let tsI := Lean.mkIdent `ts
  let tI := Lean.mkIdent `t
  let hrunI := Lean.mkIdent `hrun
  let hwI := Lean.mkIdent `hw
  let hsubI := Lean.mkIdent `hsub
  let hst'I := Lean.mkIdent `hst'
  let hvI := Lean.mkIdent `hv
  let hfreshI := Lean.mkIdent `hfresh
  let st''I := Lean.mkIdent `st''
  let uvarI := Lean.mkIdent `uvar
  let huni1I := Lean.mkIdent `huni1
  let huni2I := Lean.mkIdent `huni2
  let huni3I := Lean.mkIdent `huni3
  let huni4I := Lean.mkIdent `huni4
  let huni5I := Lean.mkIdent `huni5
  let steps ← match n.getNat with
    | 0 => `(tactic| skip)
    | 1 => `(tactic| (
        obtain ⟨hconv1, _, _⟩ := completionStep hwStart ($huni1I) ($hsubI)))
    | 2 => `(tactic| (
        have hw1 := tWfs_step_unify hwStart ($huni1I)
        obtain ⟨hconv2, _, hsub2⟩ := completionStep hw1 ($huni2I) ($hsubI)
        obtain ⟨hconv1, _, _⟩ := completionStep hwStart ($huni1I) hsub2))
    | 3 => `(tactic| (
        have hw1 := tWfs_step_unify hwStart ($huni1I)
        have hw2 := tWfs_step_unify hw1 ($huni2I)
        obtain ⟨hconv3, _, hsub3⟩ := completionStep hw2 ($huni3I) ($hsubI)
        obtain ⟨hconv2, _, hsub2⟩ := completionStep hw1 ($huni2I) hsub3
        obtain ⟨hconv1, _, _⟩ := completionStep hwStart ($huni1I) hsub2))
    | 4 => `(tactic| (
        have hw1 := tWfs_step_unify hwStart ($huni1I)
        have hw2 := tWfs_step_unify hw1 ($huni2I)
        have hw3 := tWfs_step_unify hw2 ($huni3I)
        obtain ⟨hconv4, _, hsub4⟩ := completionStep hw3 ($huni4I) ($hsubI)
        obtain ⟨hconv3, _, hsub3⟩ := completionStep hw2 ($huni3I) hsub4
        obtain ⟨hconv2, _, hsub2⟩ := completionStep hw1 ($huni2I) hsub3
        obtain ⟨hconv1, _, _⟩ := completionStep hwStart ($huni1I) hsub2))
    | 5 => `(tactic| (
        have hw1 := tWfs_step_unify hwStart ($huni1I)
        have hw2 := tWfs_step_unify hw1 ($huni2I)
        have hw3 := tWfs_step_unify hw2 ($huni3I)
        have hw4 := tWfs_step_unify hw3 ($huni4I)
        obtain ⟨hconv5, _, hsub5⟩ := completionStep hw4 ($huni5I) ($hsubI)
        obtain ⟨hconv4, _, hsub4⟩ := completionStep hw3 ($huni4I) hsub5
        obtain ⟨hconv3, _, hsub3⟩ := completionStep hw2 ($huni3I) hsub4
        obtain ⟨hconv2, _, hsub2⟩ := completionStep hw1 ($huni2I) hsub3
        obtain ⟨hconv1, _, _⟩ := completionStep hwStart ($huni1I) hsub2))
    | _ => Lean.Macro.throwError "op_sound: expected 0..5"
  `(tactic| (
    have hwS : tWfs ($sI) :=
      subCompletionWfs (numTvs ($tenvI)) (($st'I)).nextUvar (($st'I)).subst
        ($cI) ($sI)
        ⟨constrainOpWfs ($lI) ($opI) ($tsI) ($stI) ($tI) ($st'I) ($hrunI) ($hwI),
          ($hsubI)⟩
    subst $opI
    subst $tsI
    try simp only [($hst'I)] at *
    try simp only [InferState.subst] at *
    first
    | (have hwStart : tWfs (($st''I)).subst := by
         have hsubst : (($st''I)).subst = (($stI)).subst := by
           first
           | (obtain ⟨_, hEq⟩ :=
                (freshUvarSuccess ($stI) ($tI) ($st''I)).mp ($hfreshI)
              simp [hEq])
           | (obtain ⟨_, hEq⟩ :=
                (freshUvarSuccess ($stI) ($uvarI) ($st''I)).mp ($hfreshI)
              simp [hEq])
         rw [hsubst]
         exact ($hwI))
    | (have hwStart : tWfs (($stI)).subst := ($hwI))
    | (have hwStart : tWfs (($st'I)).subst := ($hwI))
    $steps
    first
    | simp only [← ($hvI)] at *
    | skip
    try simp only [convertT_tWalkstar_app ($sI) hwS, convertT_appNil ($sI) hwS,
      List.map_cons, List.map_nil] at *
    all_goals first
    | simp_all [typeOp, Tint, TintNum, Tchar, TcharNum, Tstring,
        TstringNum, Tword8, Tword8Num, Tword64, Tword64Num, Tword8array,
        Tword8arrayNum, Tref, TrefNum, Tfn, TfnNum, Ttup, TtupNum,
        Tvector, TvectorNum, Tarray, TarrayNum, Tlist, TlistNum, Tbool,
        TboolNum, Tdouble, TdoubleNum, Core.wordTc, typeOf_eq_app_tNumOf]
    | simp_all [typeOp, Tint, TintNum, Tchar, TcharNum, Tstring,
        TstringNum, Tword8, Tword8Num, Tword64, Tword64Num, Tword8array,
        Tword8arrayNum, Tref, TrefNum, Tfn, TfnNum, Ttup, TtupNum,
        Tvector, TvectorNum, Tarray, TarrayNum, Tlist, TlistNum, Tbool,
        TboolNum, Tdouble, TdoubleNum, Core.wordTc, typeOf_eq_app_tNumOf]
  ))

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
completion implies well-formedness of the final `s`.
Length note: HOL proof is 25 lines (470-494) plus the 16-line binop_tac
(436-451). The Lean theorem proof is 135 lines, the shared op_sound macro is
100 lines, and the private completionStep, conversion and replicate helpers add
about 100 lines, about 335 lines in total (about 3x the HOL proof plus tactic). -/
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
  · rcases h with ⟨p, p0, t1, s1, hop, hsupp, hts, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨w, sh, n, t1, s1, hop, hts, huni1, hst', hv⟩
    cases w
    all_goals op_sound 1
  · rcases h with ⟨t1, t2, s1, hop, hts, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨test0, p, t1, s1, t1', s2, hop, hsupp, hts,
        huni1, huni2, hst', hv⟩
    op_sound 2
  · rcases h with ⟨t1, t2, st'', s1, hop, hts, hfresh, huni1, hst'⟩
    op_sound 1
  · rcases h with ⟨t1, t2, s1, hop, hts, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t0, hop, hts, hv, hst'⟩
    op_sound 0
  · rcases h with ⟨t1, st'', s1, hop, hts, hfresh, huni1, hst'⟩
    op_sound 1
  · rcases h with ⟨t1, s1, t1', s2, hop, hts, huni1, huni2, hst', hv⟩
    op_sound 2
  · rcases h with ⟨t1, s1, t1', s2, hop, hts, huni1, huni2, hst', hv⟩
    op_sound 2
  · rcases h with ⟨t1, s1, hop, hts, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, hop, hts,
        huni1, huni2, huni3, hst', hv⟩
    op_sound 3
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, hop, hts,
        huni1, huni2, huni3, hst', hv⟩
    op_sound 3
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, t1_4, s4, t1_5, s5,
        hop, hts, huni1, huni2, huni3, huni4, huni5, hst', hv⟩
    op_sound 5
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, hop, hts,
        huni1, huni2, huni3, hst', hv⟩
    op_sound 3
  · rcases h with ⟨t1, s1, t1', s2, t1'', s3, t1_4, s4, t1_5, s5,
        hop, hts, huni1, huni2, huni3, huni4, huni5, hst', hv⟩
    op_sound 5
  · rcases h with ⟨t1, s1, hop, hts, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, s1, hop, hts, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, s1, t1', s2, hop, hts, huni1, huni2, hst', hv⟩
    op_sound 2
  · rcases h with ⟨t1, s1, hop, hts, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, s1, hop, hts, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, uvar, st'', s1, hop, hts, hfresh, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, t2, st'', s1, s2, hop, hts, hfresh,
        huni1, huni2, hst'⟩
    op_sound 2
  · rcases h with ⟨t1, uvar, st'', s1, hop, hts, hfresh, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, t2, s1, hop, hts, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, uvar, st'', s1, hop, hts, hfresh, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, t2, st'', s1, s2, hop, hts, hfresh,
        huni1, huni2, hst'⟩
    op_sound 2
  · rcases h with ⟨t1, uvar, st'', s1, hop, hts, hfresh, huni1, hst', hv⟩
    op_sound 1
  · rcases h with ⟨t1, t2, t3, s1, s2, hop, hts,
        huni1, huni2, hst', hv⟩
    op_sound 2
  · rcases h with ⟨t1, t2, uvar, st'', s1, s2, hop, hts, hfresh,
        huni1, huni2, hst', hv⟩
    op_sound 2
  · rcases h with ⟨t1, s1, t1', s2, hop, hts, huni1, huni2, hst', hv⟩
    op_sound 2
  · rcases h with ⟨m, t1, s1, t1', s2, hop, hts,
        huni1, huni2, hst', hv⟩
    op_sound 2

end Flapjack.Compiler.Inference.InferESound
