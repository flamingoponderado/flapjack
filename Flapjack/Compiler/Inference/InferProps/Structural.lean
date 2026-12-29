module

public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.Infer.Constraint
public import Flapjack.Compiler.Inference.Infer.TypeNameCheckState
public import Flapjack.Translator.Monadic.MonadBase

@[expose] public section

/-! Simple structural properties of source inference. -/
namespace Flapjack.Compiler.Inference.InferProps.Structural
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Translator.Monadic.MonadBase

/-- Original `infer_funs_length`: successful inference of a mutually recursive
function list produces one type per function.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_funs_length"]
theorem inferFunsLength (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
    (funs : List (VarN × VarN × Flapjack.AstHOL.Exp)) (ts : List InferT)
    (st1 st2 : InferState)
    (h : inferFunsModel l ienv funs st1 = (.success ts, st2)) :
    funs.length = ts.length := by
  induction funs generalizing ts st1 st2 with
  | nil =>
    simp only [inferFunsModel] at h
    cases h
    rfl
  | cons entry rest ih =>
    rcases entry with ⟨f, x, e⟩
    simp only [inferFunsModel] at h
    rw [bindSuccess] at h
    rcases h with ⟨uvar, st', _, hrest⟩
    rw [bindSuccess] at hrest
    rcases hrest with ⟨t, st'', _, hrest⟩
    rw [bindSuccess] at hrest
    rcases hrest with ⟨ts', st''', hfuns, hret⟩
    cases hret
    simp only [List.length_cons]
    have hlen := ih ts' st'' st2 hfuns
    simp [hlen]

private def PreservesNextId {α ε : Type} (op : M InferState α ε) : Prop :=
  ∀ s : InferState, (op s).2.nextId = s.nextId

private theorem preservesNextIdRet {α ε : Type} (x : α) :
    PreservesNextId (ret x : M InferState α ε) := by
  intro s
  rfl

private theorem preservesNextIdBind {α β ε : Type}
    (op : M InferState α ε) (next : α → M InferState β ε)
    (h : PreservesNextId op) (hn : ∀ a, PreservesNextId (next a)) :
    PreservesNextId (bind op next) := by
  intro s
  cases eq : op s with
  | mk result st =>
    have hs : st.nextId = s.nextId := by
      have h0 := h s
      rw [eq] at h0
      exact h0
    cases result with
    | success value =>
      simp only [Flapjack.Translator.Monadic.MonadBase.bind, eq]
      rw [hn value st, hs]
    | failure error =>
      simp only [Flapjack.Translator.Monadic.MonadBase.bind, eq]
      exact hs

private theorem preservesNextIdIgnoreBind {α β ε : Type}
    (op : M InferState α ε) (next : M InferState β ε)
    (h : PreservesNextId op) (hn : PreservesNextId next) :
    PreservesNextId (ignoreBind op next) := by
  intro s
  cases eq : op s with
  | mk result st =>
    have hs : st.nextId = s.nextId := by
      have h0 := h s
      rw [eq] at h0
      exact h0
    cases result with
    | success _ =>
      simp only [Flapjack.Translator.Monadic.MonadBase.ignoreBind, eq]
      rw [hn st, hs]
    | failure _ =>
      simp only [Flapjack.Translator.Monadic.MonadBase.ignoreBind, eq]
      exact hs

private theorem preservesNextIdFailwith {α error : Type} (l : LocErrInfo) (msg : error) :
    PreservesNextId (failwith (state := InferState) (value := α) l msg) := by
  intro s
  rfl

private theorem preservesNextIdGuard {error : Type} (p : Bool) (l : LocErrInfo)
    (msg : error) :
    PreservesNextId (guard (state := InferState) (error := error) p l msg) := by
  intro s
  cases p
  · rfl
  · rfl

private theorem preservesNextIdLookupStEx {α : Type} (l : LocErrInfo) (kind : MlString)
    (id : Ident MlString MlString) (env : Namespace MlString MlString α) :
    PreservesNextId (lookupStEx (state := InferState) l kind id env) := by
  intro s
  unfold lookupStEx
  split
  · rfl
  · rfl

private theorem preservesNextIdFreshUvar {ε : Type} :
    PreservesNextId (freshUvar (ε := ε) : M InferState InferT ε) := by
  intro s
  rfl

private theorem preservesNextIdFreshUvars {ε : Type} (n : Nat) :
    PreservesNextId (freshUvars (ε := ε) n) := by
  induction n with
  | zero =>
    intro s
    simp [freshUvars, ret]
  | succ n ih =>
    intro s
    have hstep : freshUvars (ε := ε) (n + 1) =
        bind (freshUvar (ε := ε)) (fun v =>
          bind (freshUvars (ε := ε) n) (fun vs => ret (v :: vs))) := by
      rw [freshUvars]
      simp
    rw [hstep]
    exact (preservesNextIdBind _ _ preservesNextIdFreshUvar
      (fun _ => preservesNextIdBind _ _ ih (fun _ => preservesNextIdRet _))) s

private theorem preservesNextIdAddConstraintModel (l : LocErrInfo) (a b : InferT) :
    PreservesNextId (addConstraintModel l a b) := by
  intro s
  unfold addConstraintModel
  split
  · rfl
  · rfl

private theorem preservesNextIdAddConstraintsModel (l : LocErrInfo) :
    ∀ ts1 ts2, PreservesNextId (addConstraintsModel l ts1 ts2) := by
  intro ts1
  induction ts1 with
  | nil =>
    intro ts2 s
    cases ts2 with
    | nil => simp [addConstraintsModel, ret]
    | cons b bs => simp [addConstraintsModel, failwith]
  | cons a as ih =>
    intro ts2 s
    cases ts2 with
    | nil => simp [addConstraintsModel, failwith]
    | cons b bs =>
      simp only [addConstraintsModel]
      exact (preservesNextIdBind _ _ (preservesNextIdAddConstraintModel l a b)
        (fun _ => preservesNextIdBind _ _ (ih bs) (fun _ => preservesNextIdRet _))) s

private theorem preservesNextIdTypeNameCheckSubst
    (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
    (fvs : List MlString) (t : AstT) :
    PreservesNextId (typeNameCheckSubst (state := InferState) l f env fvs t) := by
  intro s
  have hs := typeNameCheckPreservesState (σ := InferState) l f env fvs t s
  rw [hs]

private theorem preservesNextIdCheckDupsExec {α error : Type} [DecidableEq α]
    (l : LocErrInfo) (f : α → error) (xs : List α) :
    PreservesNextId (checkDupsExec (state := InferState) (error := error) l f xs) := by
  induction xs with
  | nil =>
    intro s
    simp [checkDupsExec, ret]
  | cons x xs ih =>
    intro s
    by_cases h : x ∈ xs
    · simp [checkDupsExec, h, failwith]
    · simp [checkDupsExec, h]
      exact ih s

private theorem preservesNextIdCheckDups {α error : Type} (l : LocErrInfo)
    (f : α → error) (xs : List α) :
    PreservesNextId (checkDups (state := InferState) (error := error) l f xs) := by
  intro s
  let : DecidableEq α := Classical.typeDecidableEq α
  have h : PreservesNextId
      (checkDupsExec (state := InferState) (error := error) l f xs) :=
    preservesNextIdCheckDupsExec l f xs
  unfold checkDups
  exact h s

mutual
private theorem preservesNextIdInferPatternModel (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env)
    (p : Pat) : PreservesNextId (inferPatternModel l cenv p) := by
  cases p with
  | pvar name =>
    simp only [inferPatternModel]
    exact preservesNextIdBind _ _ preservesNextIdFreshUvar (fun _ => preservesNextIdRet _)
  | pany =>
    simp only [inferPatternModel]
    exact preservesNextIdBind _ _ preservesNextIdFreshUvar (fun _ => preservesNextIdRet _)
  | plit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferPatternModel]
      exact preservesNextIdRet _
    | char _ =>
      simp only [inferPatternModel]
      exact preservesNextIdRet _
    | strLit _ =>
      simp only [inferPatternModel]
      exact preservesNextIdRet _
    | word8 _ =>
      simp only [inferPatternModel]
      exact preservesNextIdRet _
    | word64 _ =>
      simp only [inferPatternModel]
      exact preservesNextIdRet _
    | float64 _ =>
      simp only [inferPatternModel]
      exact preservesNextIdFailwith _ _
  | pcon cn ps =>
    cases cn with
    | none =>
      simp only [inferPatternModel]
      exact preservesNextIdBind _ _
        (preservesNextIdInferPatternsModel l cenv ps)
        (fun _ => preservesNextIdRet _)
    | some name =>
      simp only [inferPatternModel]
      apply preservesNextIdBind _ _ (preservesNextIdLookupStEx _ _ _ _)
      intro p1
      rcases p1 with ⟨tvs, expected, tid⟩
      apply preservesNextIdBind _ _
        (preservesNextIdInferPatternsModel l cenv ps)
      intro p2
      rcases p2 with ⟨actual, bindings⟩
      apply preservesNextIdBind _ _ (preservesNextIdFreshUvars _)
      intro fresh
      apply preservesNextIdIgnoreBind _ _
        (preservesNextIdGuard _ _ _)
      apply preservesNextIdIgnoreBind _ _
        (preservesNextIdAddConstraintsModel _ _ _)
      exact preservesNextIdRet _
  | pref p =>
    simp only [inferPatternModel]
    exact preservesNextIdBind _ _
      (preservesNextIdInferPatternModel l cenv p)
      (fun _ => preservesNextIdRet _)
  | pas p name =>
    simp only [inferPatternModel]
    exact preservesNextIdBind _ _
      (preservesNextIdInferPatternModel l cenv p)
      (fun _ => preservesNextIdRet _)
  | ptannot p typ =>
    simp only [inferPatternModel]
    apply preservesNextIdBind _ _
      (preservesNextIdInferPatternModel l cenv p)
    intro p1
    rcases p1 with ⟨t, bindings⟩
    apply preservesNextIdBind _ _ (preservesNextIdTypeNameCheckSubst _ _ _ _ _)
    intro typ'
    apply preservesNextIdIgnoreBind _ _
      (preservesNextIdAddConstraintModel _ _ _)
    exact preservesNextIdRet _
termination_by sizeOf p

private theorem preservesNextIdInferPatternsModel (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env)
    (ps : List Pat) : PreservesNextId (inferPatternsModel l cenv ps) := by
  cases ps with
  | nil =>
    simp only [inferPatternsModel]
    exact preservesNextIdRet _
  | cons p ps =>
    simp only [inferPatternsModel]
    apply preservesNextIdBind _ _
      (preservesNextIdInferPatternModel l cenv p)
    intro p1
    rcases p1 with ⟨t, bindings⟩
    apply preservesNextIdBind _ _
      (preservesNextIdInferPatternsModel l cenv ps)
    intro p2
    exact preservesNextIdRet _
termination_by sizeOf ps
end

/-- Original `infer_p_next_id_const`: pattern inference keeps the next
identifier counter unchanged.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_p_next_id_const"]
theorem inferPatternNextIdConst :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Pat) (st : InferState)
      (t : InferT) (env : PatternBindings) (st' : InferState),
      inferPatternModel l cenv p st = (.success (t, env), st') →
      st.nextId = st'.nextId) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Pat) (st : InferState)
      (ts : List InferT) (env : PatternBindings) (st' : InferState),
      inferPatternsModel l cenv ps st = (.success (ts, env), st') →
      st.nextId = st'.nextId) := by
  constructor
  · intro l cenv p st t env st' h
    have hs := preservesNextIdInferPatternModel l cenv p st
    rw [h] at hs
    exact hs.symm
  · intro l cenv ps st ts env st' h
    have hs := preservesNextIdInferPatternsModel l cenv ps st
    rw [h] at hs
    exact hs.symm

end Flapjack.Compiler.Inference.InferProps.Structural
