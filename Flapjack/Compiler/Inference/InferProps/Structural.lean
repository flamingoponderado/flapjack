module

public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.Infer.Declaration
public import Flapjack.HOL.Unification.Subst.Empty
public import Flapjack.Translator.Monadic.MonadBase

@[expose] public section

/-! Simple structural properties of source inference. -/
namespace Flapjack.Compiler.Inference.InferProps.Structural
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Declaration
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.TypeDefinitions
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

/-- Re-exported canonical codec witness for the `InferState.subst` field. -/
theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module relation witness for theorems that traverse `InferState.subst`. -/
theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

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

private def NextIdRel (s s' : InferState) : Prop := s.nextId = s'.nextId

private theorem nextIdStep : InferStep NextIdRel where
  refl := by
    intro s
    rfl
  trans := by
    intro a b c h1 h2
    exact h1.trans h2
  fresh := by
    intro s
    rfl
  unify := by
    intro s t1 t2 m hm
    rfl

private def NextUvarRel (s s' : InferState) : Prop := s.nextUvar ≤ s'.nextUvar

private theorem nextUvarStep : InferStep NextUvarRel where
  refl := by
    intro s
    exact le_refl _
  trans := by
    intro a b c h1 h2
    exact le_trans h1 h2
  fresh := by
    intro s
    exact Nat.le_succ s.nextUvar
  unify := by
    intro s t1 t2 m hm
    exact le_refl s.nextUvar

private def ConstraintsRel (s s' : InferState) : Prop :=
  ∃ ts : List (InferT × InferT), pureAddConstraints s.subst ts s'.subst

private theorem constraintsStep : InferStep ConstraintsRel where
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
    simpa using h
  unify := by
    intro s t1 t2 m hm h
    exact tUnifyWfs s.subst t1 t2 m ⟨h, hm⟩

/-- Original `infer_p_next_id_const`: pattern inference keeps the next
identifier counter unchanged.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_p_next_id_const"]
theorem inferPatternNextIdConst :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Pat) (st : InferState) (t : InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternModel l cenv p st = (.success (t, env), st') →
      st.nextId = st'.nextId) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Pat) (st : InferState) (ts : List InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternsModel l cenv ps st = (.success (ts, env), st') →
      st.nextId = st'.nextId) := by
  constructor
  · intro l cenv p st t env st' h
    have hrel : NextIdRel st st' :=
      keepsInferPatternModel nextIdStep l cenv p st (t, env) st' h
    exact hrel
  · intro l cenv ps st ts env st' h
    have hrel : NextIdRel st st' :=
      keepsInferPatternsModel nextIdStep l cenv ps st (ts, env) st' h
    exact hrel

/-- Original `infer_p_next_uvar_mono`: pattern inference never decreases the
fresh-variable counter.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_p_next_uvar_mono"]
theorem inferPatternNextUvarMono :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Pat) (st : InferState) (t : InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternModel l cenv p st = (.success (t, env), st') →
      st.nextUvar ≤ st'.nextUvar) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Pat) (st : InferState) (ts : List InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternsModel l cenv ps st = (.success (ts, env), st') →
      st.nextUvar ≤ st'.nextUvar) := by
  constructor
  · intro l cenv p st t env st' h
    have hrel : NextUvarRel st st' :=
      keepsInferPatternModel nextUvarStep l cenv p st (t, env) st' h
    exact hrel
  · intro l cenv ps st ts env st' h
    have hrel : NextUvarRel st st' :=
      keepsInferPatternsModel nextUvarStep l cenv ps st (ts, env) st' h
    exact hrel

/-- Original `infer_p_constraints`: successful pattern inference only adds
constraints to the current substitution.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice.
Length note: HOL is 17 lines from the Theorem line through QED; Lean is 38
lines including the private helper `constraintsStep` (2.2x); the theorem is 20. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_p_constraints"
  (fmap_as_finite_support := [subst])]
theorem inferPatternConstraints :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Pat) (st : InferState) (t : InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternModel l cenv p st = (.success (t, env), st') →
      ∃ ts : List (InferT × InferT), pureAddConstraints st.subst ts st'.subst) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Pat) (st : InferState) (ts : List InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternsModel l cenv ps st = (.success (ts, env), st') →
      ∃ ts' : List (InferT × InferT), pureAddConstraints st.subst ts' st'.subst) := by
  constructor
  · intro l cenv p st t env st' h
    have hrel : ConstraintsRel st st' :=
      keepsInferPatternModel constraintsStep l cenv p st (t, env) st' h
    exact hrel
  · intro l cenv ps st ts env st' h
    have hrel : ConstraintsRel st st' :=
      keepsInferPatternsModel constraintsStep l cenv ps st (ts, env) st' h
    exact hrel

/-- Original `infer_p_wfs`: pattern inference preserves well-formedness of the
substitution.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_p_wfs"
  (fmap_as_finite_support := [subst])]
theorem inferPatternWfs :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Pat) (st : InferState) (t : InferT) (env : PatternBindings)
      (st' : InferState),
      tWfs st.subst ∧ inferPatternModel l cenv p st = (.success (t, env), st') →
      tWfs st'.subst) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Pat) (st : InferState) (ts : List InferT) (env : PatternBindings)
      (st' : InferState),
      tWfs st.subst ∧ inferPatternsModel l cenv ps st = (.success (ts, env), st') →
      tWfs st'.subst) := by
  constructor
  · intro l cenv p st t env st' h
    have hrel : WfsRel st st' :=
      keepsInferPatternModel wfsStep l cenv p st (t, env) st' h.2
    exact hrel h.1
  · intro l cenv ps st ts env st' h
    have hrel : WfsRel st st' :=
      keepsInferPatternsModel wfsStep l cenv ps st (ts, env) st' h.2
    exact hrel h.1

/-- Original `infer_e_next_id_const`: expression inference keeps the next
identifier counter unchanged.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_e_next_id_const"]
theorem inferExpNextIdConst :
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (e : Flapjack.AstHOL.Exp) (st st' : InferState) (t : InferT),
      inferExpModel l ienv e st = (.success t, st') →
      st.nextId = st'.nextId) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (es : List Flapjack.AstHOL.Exp) (st st' : InferState) (ts : List InferT),
      inferExpListModel l ienv es st = (.success ts, st') →
      st.nextId = st'.nextId) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (pes : List (Pat × Flapjack.AstHOL.Exp)) (t1 t2 : InferT)
      (st st' : InferState),
      inferPesModel l ienv pes t1 t2 st = (.success (), st') →
      st.nextId = st'.nextId) ∧
    ∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (funs : List (VarN × VarN × Flapjack.AstHOL.Exp))
      (st st' : InferState) (ts : List InferT),
      inferFunsModel l ienv funs st = (.success ts, st') →
      st.nextId = st'.nextId := by
  constructor
  · intro l ienv e st st' t h
    have hrel : NextIdRel st st' :=
      keepsInferExpModel nextIdStep l ienv e st t st' h
    exact hrel
  constructor
  · intro l ienv es st st' ts h
    have hrel : NextIdRel st st' :=
      keepsInferExpListModel nextIdStep l ienv es st ts st' h
    exact hrel
  constructor
  · intro l ienv pes t1 t2 st st' h
    have hrel : NextIdRel st st' :=
      keepsInferPesModel nextIdStep l ienv pes t1 t2 st () st' h
    exact hrel
  · intro l ienv funs st st' ts h
    have hrel : NextIdRel st st' :=
      keepsInferFunsModel nextIdStep l ienv funs st ts st' h
    exact hrel

/-- Original `infer_e_next_uvar_mono`: expression inference never decreases the
fresh-variable counter.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_e_next_uvar_mono"]
theorem inferExpNextUvarMono :
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (e : Flapjack.AstHOL.Exp) (st st' : InferState) (t : InferT),
      inferExpModel l ienv e st = (.success t, st') →
      st.nextUvar ≤ st'.nextUvar) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (es : List Flapjack.AstHOL.Exp) (st st' : InferState) (ts : List InferT),
      inferExpListModel l ienv es st = (.success ts, st') →
      st.nextUvar ≤ st'.nextUvar) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (pes : List (Pat × Flapjack.AstHOL.Exp)) (t1 t2 : InferT)
      (st st' : InferState),
      inferPesModel l ienv pes t1 t2 st = (.success (), st') →
      st.nextUvar ≤ st'.nextUvar) ∧
    ∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (funs : List (VarN × VarN × Flapjack.AstHOL.Exp))
      (st st' : InferState) (ts : List InferT),
      inferFunsModel l ienv funs st = (.success ts, st') →
      st.nextUvar ≤ st'.nextUvar := by
  constructor
  · intro l ienv e st st' t h
    have hrel : NextUvarRel st st' :=
      keepsInferExpModel nextUvarStep l ienv e st t st' h
    exact hrel
  constructor
  · intro l ienv es st st' ts h
    have hrel : NextUvarRel st st' :=
      keepsInferExpListModel nextUvarStep l ienv es st ts st' h
    exact hrel
  constructor
  · intro l ienv pes t1 t2 st st' h
    have hrel : NextUvarRel st st' :=
      keepsInferPesModel nextUvarStep l ienv pes t1 t2 st () st' h
    exact hrel
  · intro l ienv funs st st' ts h
    have hrel : NextUvarRel st st' :=
      keepsInferFunsModel nextUvarStep l ienv funs st ts st' h
    exact hrel

/-- Original `infer_e_constraints`: successful expression inference only adds
constraints to the current substitution.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_e_constraints"
  (fmap_as_finite_support := [subst])]
theorem inferExpConstraints :
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (e : Flapjack.AstHOL.Exp) (st st' : InferState) (t : InferT),
      inferExpModel l ienv e st = (.success t, st') →
      ∃ ts : List (InferT × InferT), pureAddConstraints st.subst ts st'.subst) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (es : List Flapjack.AstHOL.Exp) (st st' : InferState) (ts : List InferT),
      inferExpListModel l ienv es st = (.success ts, st') →
      ∃ ts : List (InferT × InferT), pureAddConstraints st.subst ts st'.subst) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (pes : List (Pat × Flapjack.AstHOL.Exp)) (t1 t2 : InferT)
      (st st' : InferState),
      inferPesModel l ienv pes t1 t2 st = (.success (), st') →
      ∃ ts : List (InferT × InferT), pureAddConstraints st.subst ts st'.subst) ∧
    ∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (funs : List (VarN × VarN × Flapjack.AstHOL.Exp))
      (st st' : InferState) (ts' : List InferT),
      inferFunsModel l ienv funs st = (.success ts', st') →
      ∃ ts : List (InferT × InferT), pureAddConstraints st.subst ts st'.subst := by
  constructor
  · intro l ienv e st st' t h
    have hrel : ConstraintsRel st st' :=
      keepsInferExpModel constraintsStep l ienv e st t st' h
    exact hrel
  constructor
  · intro l ienv es st st' ts h
    have hrel : ConstraintsRel st st' :=
      keepsInferExpListModel constraintsStep l ienv es st ts st' h
    exact hrel
  constructor
  · intro l ienv pes t1 t2 st st' h
    have hrel : ConstraintsRel st st' :=
      keepsInferPesModel constraintsStep l ienv pes t1 t2 st () st' h
    exact hrel
  · intro l ienv funs st st' ts' h
    have hrel : ConstraintsRel st st' :=
      keepsInferFunsModel constraintsStep l ienv funs st ts' st' h
    exact hrel

/-- Original `infer_e_wfs`: expression inference preserves well-formedness of
the substitution.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_e_wfs"
  (fmap_as_finite_support := [subst])]
theorem inferExpWfs :
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (e : Flapjack.AstHOL.Exp) (st st' : InferState) (t : InferT),
      inferExpModel l ienv e st = (.success t, st') ∧ tWfs st.subst →
      tWfs st'.subst) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (es : List Flapjack.AstHOL.Exp) (st st' : InferState) (ts : List InferT),
      inferExpListModel l ienv es st = (.success ts, st') ∧ tWfs st.subst →
      tWfs st'.subst) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (pes : List (Pat × Flapjack.AstHOL.Exp)) (t1 t2 : InferT)
      (st st' : InferState),
      inferPesModel l ienv pes t1 t2 st = (.success (), st') ∧ tWfs st.subst →
      tWfs st'.subst) ∧
    ∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (funs : List (VarN × VarN × Flapjack.AstHOL.Exp))
      (st st' : InferState) (ts' : List InferT),
      inferFunsModel l ienv funs st = (.success ts', st') ∧ tWfs st.subst →
      tWfs st'.subst := by
  constructor
  · intro l ienv e st st' t h
    have hrel : WfsRel st st' :=
      keepsInferExpModel wfsStep l ienv e st t st' h.1
    exact hrel h.2
  constructor
  · intro l ienv es st st' ts h
    have hrel : WfsRel st st' :=
      keepsInferExpListModel wfsStep l ienv es st ts st' h.1
    exact hrel h.2
  constructor
  · intro l ienv pes t1 t2 st st' h
    have hrel : WfsRel st st' :=
      keepsInferPesModel wfsStep l ienv pes t1 t2 st () st' h.1
    exact hrel h.2
  · intro l ienv funs st st' ts' h
    have hrel : WfsRel st st' :=
      keepsInferFunsModel wfsStep l ienv funs st ts' st' h.1
    exact hrel h.2

mutual
private theorem inferPatternBindingsModel (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env) (p : Pat) (st : InferState)
    (t : InferT) (env : PatternBindings) (st' : InferState)
    (h : inferPatternModel l cenv p st = (.success (t, env), st')) :
    patBindings p = env.map Prod.fst := by
  cases p with
  | pvar name =>
    simp only [inferPatternModel] at h
    rw [bindSuccess] at h
    rcases h with ⟨v, st1, _, hret⟩
    simp only [ret] at hret
    cases hret
    simp [patBindings]
  | pany =>
    simp only [inferPatternModel] at h
    rw [bindSuccess] at h
    rcases h with ⟨v, st1, _, hret⟩
    simp only [ret] at hret
    cases hret
    simp [patBindings]
  | plit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferPatternModel, ret] at h
      cases h
      simp [patBindings]
    | char _ =>
      simp only [inferPatternModel, ret] at h
      cases h
      simp [patBindings]
    | strLit _ =>
      simp only [inferPatternModel, ret] at h
      cases h
      simp [patBindings]
    | word8 _ =>
      simp only [inferPatternModel, ret] at h
      cases h
      simp [patBindings]
    | word64 _ =>
      simp only [inferPatternModel, ret] at h
      cases h
      simp [patBindings]
    | float64 _ =>
      simp [inferPatternModel, failwith] at h
  | pcon cn ps =>
    cases cn with
    | none =>
      simp only [inferPatternModel] at h
      rw [bindSuccess] at h
      rcases h with ⟨v, st1, hps, hret⟩
      rcases v with ⟨ts, bindings⟩
      have ih := inferPatternBindingsList l cenv ps st ts bindings st1 hps
      dsimp only at hret
      simp only [ret] at hret
      cases hret
      simpa [patBindings] using ih
    | some name =>
      simp only [inferPatternModel] at h
      rw [bindSuccess] at h
      rcases h with ⟨v1, st1, _, h⟩
      rcases v1 with ⟨tvs, expected, tid⟩
      dsimp only at h
      rw [bindSuccess] at h
      rcases h with ⟨v2, st2, hps, h⟩
      rcases v2 with ⟨actual, bindings⟩
      have ih := inferPatternBindingsList l cenv ps st1 actual bindings st2 hps
      dsimp only at h
      rw [bindSuccess] at h
      rcases h with ⟨fresh, st3, _, h⟩
      rw [ignoreBindSuccess] at h
      rcases h with ⟨u1, st4, _, h⟩
      rw [ignoreBindSuccess] at h
      rcases h with ⟨u2, st5, _, hret⟩
      simp only [ret] at hret
      cases hret
      simpa [patBindings] using ih
  | pref p =>
    simp only [inferPatternModel] at h
    rw [bindSuccess] at h
    rcases h with ⟨v, st1, hp, hret⟩
    rcases v with ⟨t1, bindings⟩
    have ih := inferPatternBindingsModel l cenv p st t1 bindings st1 hp
    dsimp only at hret
    simp only [ret] at hret
    cases hret
    simpa [patBindings] using ih
  | pas p name =>
    simp only [inferPatternModel] at h
    rw [bindSuccess] at h
    rcases h with ⟨v, st1, hp, hret⟩
    rcases v with ⟨t1, bindings⟩
    have ih := inferPatternBindingsModel l cenv p st t1 bindings st1 hp
    dsimp only at hret
    simp only [ret] at hret
    cases hret
    simp [patBindings, ih, List.map_append]
  | ptannot p typ =>
    simp only [inferPatternModel] at h
    rw [bindSuccess] at h
    rcases h with ⟨v, st1, hp, h⟩
    rcases v with ⟨t1, bindings⟩
    have ih := inferPatternBindingsModel l cenv p st t1 bindings st1 hp
    dsimp only at h
    rw [bindSuccess] at h
    rcases h with ⟨v2, st2, _, h⟩
    rw [ignoreBindSuccess] at h
    rcases h with ⟨u, st3, _, hret⟩
    simp only [ret] at hret
    cases hret
    simpa [patBindings] using ih
termination_by sizeOf p

private theorem inferPatternBindingsList (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env) (ps : List Pat)
    (st : InferState) (ts : List InferT) (env : PatternBindings)
    (st' : InferState)
    (h : inferPatternsModel l cenv ps st = (.success (ts, env), st')) :
    patsBindings ps = env.map Prod.fst := by
  cases ps with
  | nil =>
    simp only [inferPatternsModel, ret] at h
    cases h
    simp [patsBindings]
  | cons p ps =>
    simp only [inferPatternsModel] at h
    rw [bindSuccess] at h
    rcases h with ⟨v1, st1, hp, h⟩
    rcases v1 with ⟨t1, bindings⟩
    dsimp only at h
    rw [bindSuccess] at h
    rcases h with ⟨v2, st2, hps, hret⟩
    rcases v2 with ⟨ts', rest⟩
    have ihp := inferPatternBindingsModel l cenv p st t1 bindings st1 hp
    have ihps := inferPatternBindingsList l cenv ps st1 ts' rest st2 hps
    dsimp only at hret
    simp only [ret] at hret
    cases hret
    simp [patsBindings, ihp, ihps, List.map_append]
termination_by sizeOf ps
end

/-- Original `infer_p_bindings`: successful pattern inference returns the
source-order pattern binding names.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice.
Length note: HOL is 31 lines from the Theorem line through QED; Lean is 148
lines (4.8x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_p_bindings"]
theorem inferPatternBindings :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Pat) (st : InferState) (t : InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternModel l cenv p st = (.success (t, env), st') →
      patBindings p = env.map Prod.fst) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Pat) (st : InferState) (ts : List InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternsModel l cenv ps st = (.success (ts, env), st') →
      patsBindings ps = env.map Prod.fst) :=
  ⟨inferPatternBindingsModel, inferPatternBindingsList⟩

private def NextIdLeRel (s s' : InferState) : Prop := s.nextId ≤ s'.nextId

private theorem nextIdLeStep : InferStep NextIdLeRel where
  refl := by
    intro s
    exact le_refl _
  trans := by
    intro a b c h1 h2
    exact le_trans h1 h2
  fresh := by
    intro s
    exact le_refl s.nextId
  unify := by
    intro s t1 t2 m hm
    exact le_refl s.nextId

private theorem keepsInitStateNextIdLe {ε : Type} :
    Keeps NextIdLeRel (initState (ε := ε)) := by
  intro s x s' h
  simp only [initState, initInferState] at h
  cases h
  exact le_refl s.nextId

private theorem keepsGetNextUvarNextIdLe {ε : Type} :
    Keeps NextIdLeRel (getNextUvar (ε := ε)) := by
  intro s x s' h
  simp only [getNextUvar] at h
  cases h
  exact le_refl s.nextId

private theorem keepsFreshIdsNextIdLe {ε : Type} (n : Nat) :
    Keeps NextIdLeRel (freshIds (ε := ε) n) := by
  intro s x s' h
  simp only [freshIds] at h
  cases h
  exact Nat.le_add_right s.nextId n

mutual
private theorem keepsInferDeclModelNextIdLe
    (ienv : Flapjack.Compiler.Inference.Infer.Env) (d : Dec) :
    Keeps NextIdLeRel (inferDeclModel ienv d) := by
  cases d with
  | dlet locs p e =>
    simp only [inferDeclModel]
    apply keepsBind nextIdLeStep
    · exact keepsInitStateNextIdLe
    · intro u
      cases u
      apply keepsBind nextIdLeStep
      · exact keepsGetNextUvarNextIdLe
      · intro n
        apply keepsBind nextIdLeStep
        · exact keepsInferExpModel nextIdLeStep _ ienv e
        · intro t1
          apply keepsBind nextIdLeStep
          · exact keepsInferPatternModel nextIdLeStep _ ienv p
          · intro p1
            rcases p1 with ⟨t2, bindings⟩
            apply keepsIgnoreBind nextIdLeStep
            · exact keepsCheckDups nextIdLeStep _ _ _
            · apply keepsBind nextIdLeStep
              · exact keepsAddConstraintModel nextIdLeStep _ t1 t2
              · intro u2
                cases u2
                apply keepsBind nextIdLeStep
                · exact keepsApplySubstList nextIdLeStep _
                · intro ts
                  apply keepsIgnoreBind nextIdLeStep
                  · exact keepsGuard nextIdLeStep _ _ _
                  · exact keepsRet nextIdLeStep _
  | dletrec locs funs =>
    simp only [inferDeclModel]
    apply keepsIgnoreBind nextIdLeStep
    · exact keepsCheckDups nextIdLeStep _ _ _
    · apply keepsBind nextIdLeStep
      · exact keepsInitStateNextIdLe
      · intro u
        cases u
        apply keepsBind nextIdLeStep
        · exact keepsGetNextUvarNextIdLe
        · intro next
          apply keepsBind nextIdLeStep
          · exact keepsFreshUvars nextIdLeStep funs.length
          · intro uvars
            apply keepsBind nextIdLeStep
            · exact keepsRet nextIdLeStep _
            · intro env'
              apply keepsBind nextIdLeStep
              · exact keepsInferFunsModel nextIdLeStep _ _ funs
              · intro funsTs
                apply keepsBind nextIdLeStep
                · exact keepsAddConstraintsModel nextIdLeStep _ uvars funsTs
                · intro u2
                  cases u2
                  apply keepsBind nextIdLeStep
                  · exact keepsApplySubstList nextIdLeStep uvars
                  · intro ts
                    exact keepsRet nextIdLeStep _
  | dtype locs tdefs =>
    simp only [inferDeclModel]
    apply keepsBind nextIdLeStep
    · exact keepsFreshIdsNextIdLe _
    · intro tids
      apply keepsBind nextIdLeStep
      · exact keepsRet nextIdLeStep _
      · intro ienvT1
        apply keepsBind nextIdLeStep
        · exact keepsRet nextIdLeStep _
        · intro ienvT2
          apply keepsIgnoreBind nextIdLeStep
          · exact keepsCheckTypeDefinition nextIdLeStep _ ienvT2 tdefs
          · exact keepsRet nextIdLeStep _
  | dtabbrev locs tvs tn t =>
    simp only [inferDeclModel]
    apply keepsIgnoreBind nextIdLeStep
    · exact keepsCheckDups nextIdLeStep _ _ _
    · apply keepsBind nextIdLeStep
      · exact keepsTypeNameCheckSubst nextIdLeStep _ _ _ _ _
      · intro t'
        exact keepsRet nextIdLeStep _
  | dexn locs cn ts =>
    simp only [inferDeclModel]
    apply keepsBind nextIdLeStep
    · exact keepsTypeNameCheckSubstList nextIdLeStep _ _ _ _ _
    · intro ts'
      exact keepsRet nextIdLeStep _
  | denv _n =>
    simp only [inferDeclModel]
    exact keepsFailwith nextIdLeStep _ _
  | dmod mn ds =>
    simp only [inferDeclModel]
    apply keepsBind nextIdLeStep
    · exact keepsInferDeclsModelNextIdLe ienv ds
    · intro ienv'
      exact keepsRet nextIdLeStep _
  | dlocal lds ds =>
    simp only [inferDeclModel]
    apply keepsBind nextIdLeStep
    · exact keepsInferDeclsModelNextIdLe ienv lds
    · intro ienv'
      exact keepsInferDeclsModelNextIdLe _ ds
termination_by sizeOf d

private theorem keepsInferDeclsModelNextIdLe
    (ienv : Flapjack.Compiler.Inference.Infer.Env) (ds : List Dec) :
    Keeps NextIdLeRel (inferDeclsModel ienv ds) := by
  cases ds with
  | nil =>
    simp only [inferDeclsModel]
    exact keepsRet nextIdLeStep _
  | cons d ds =>
    simp only [inferDeclsModel]
    apply keepsBind nextIdLeStep
    · exact keepsInferDeclModelNextIdLe ienv d
    · intro ienv'
      apply keepsBind nextIdLeStep
      · exact keepsInferDeclsModelNextIdLe _ ds
      · intro ienv''
        exact keepsRet nextIdLeStep _
termination_by sizeOf ds
end

/-- Original `infer_d_next_id_mono`: declaration inference never decreases the
next identifier counter.
`infer_d` equals HOL's definition on every input: it resets the substitution to
the empty map before using it, so no ill-formed substitution reaches `t_unify`
or `t_walkstar`.
Length note: HOL is 20 lines from the Theorem line through QED; Lean is 170
lines (8.5x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_d_next_id_mono"]
theorem inferDeclNextIdMono :
    (∀ (d : Dec) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (st : InferState) (t : Flapjack.Compiler.Inference.Infer.Env)
      (st' : InferState),
      inferDeclModel ienv d st = (.success t, st') →
      st.nextId ≤ st'.nextId) ∧
    ∀ (ds : List Dec) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (st : InferState) (ts : Flapjack.Compiler.Inference.Infer.Env)
      (st' : InferState),
      inferDeclsModel ienv ds st = (.success ts, st') →
      st.nextId ≤ st'.nextId := by
  constructor
  · intro d ienv st t st' h
    have hrel : NextIdLeRel st st' :=
      keepsInferDeclModelNextIdLe ienv d st t st' h
    exact hrel
  · intro ds ienv st ts st' h
    have hrel : NextIdLeRel st st' :=
      keepsInferDeclsModelNextIdLe ienv ds st ts st' h
    exact hrel

private theorem tWfsHolEmptyStructural :
    tWfs (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT) := by
  unfold tWfs
  have encEmpty :
      (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT).map2
        (fun p => encodeInferT p.2) = HolFiniteMapExact.holEmpty := by
    apply HolFiniteMapExact.ext_lookup
    intro key
    rfl
  rw [encEmpty]
  exact Flapjack.HOL.Unification.wfsEmpty

private theorem keepsInitStateWfs {ε : Type} :
    Keeps WfsRel (initState (ε := ε)) := by
  intro s x s' h
  simp only [initState] at h
  cases h
  intro _
  simpa [initInferState] using tWfsHolEmptyStructural

private theorem keepsGetNextUvarWfs {ε : Type} :
    Keeps WfsRel (getNextUvar (ε := ε)) := by
  intro s x s' h
  simp only [getNextUvar] at h
  cases h
  exact wfsStep.refl s

private theorem keepsFreshIdsWfs {ε : Type} (n : Nat) :
    Keeps WfsRel (freshIds (ε := ε) n) := by
  intro s x s' h
  simp only [freshIds] at h
  cases h
  intro hw
  simpa using hw

mutual
private theorem keepsInferDeclModelWfs
    (ienv : Flapjack.Compiler.Inference.Infer.Env) (d : Dec) :
    Keeps WfsRel (inferDeclModel ienv d) := by
  cases d with
  | dlet locs p e =>
    simp only [inferDeclModel]
    apply keepsBind wfsStep
    · exact keepsInitStateWfs
    · intro u
      cases u
      apply keepsBind wfsStep
      · exact keepsGetNextUvarWfs
      · intro n
        apply keepsBind wfsStep
        · exact keepsInferExpModel wfsStep _ ienv e
        · intro t1
          apply keepsBind wfsStep
          · exact keepsInferPatternModel wfsStep _ ienv p
          · intro p1
            rcases p1 with ⟨t2, bindings⟩
            apply keepsIgnoreBind wfsStep
            · exact keepsCheckDups wfsStep _ _ _
            · apply keepsBind wfsStep
              · exact keepsAddConstraintModel wfsStep _ t1 t2
              · intro u2
                cases u2
                apply keepsBind wfsStep
                · exact keepsApplySubstList wfsStep _
                · intro ts
                  apply keepsIgnoreBind wfsStep
                  · exact keepsGuard wfsStep _ _ _
                  · exact keepsRet wfsStep _
  | dletrec locs funs =>
    simp only [inferDeclModel]
    apply keepsIgnoreBind wfsStep
    · exact keepsCheckDups wfsStep _ _ _
    · apply keepsBind wfsStep
      · exact keepsInitStateWfs
      · intro u
        cases u
        apply keepsBind wfsStep
        · exact keepsGetNextUvarWfs
        · intro next
          apply keepsBind wfsStep
          · exact keepsFreshUvars wfsStep funs.length
          · intro uvars
            apply keepsBind wfsStep
            · exact keepsRet wfsStep _
            · intro env'
              apply keepsBind wfsStep
              · exact keepsInferFunsModel wfsStep _ _ funs
              · intro funsTs
                apply keepsBind wfsStep
                · exact keepsAddConstraintsModel wfsStep _ uvars funsTs
                · intro u2
                  cases u2
                  apply keepsBind wfsStep
                  · exact keepsApplySubstList wfsStep uvars
                  · intro ts
                    exact keepsRet wfsStep _
  | dtype locs tdefs =>
    simp only [inferDeclModel]
    apply keepsBind wfsStep
    · exact keepsFreshIdsWfs _
    · intro tids
      apply keepsBind wfsStep
      · exact keepsRet wfsStep _
      · intro ienvT1
        apply keepsBind wfsStep
        · exact keepsRet wfsStep _
        · intro ienvT2
          apply keepsIgnoreBind wfsStep
          · exact keepsCheckTypeDefinition wfsStep _ ienvT2 tdefs
          · exact keepsRet wfsStep _
  | dtabbrev locs tvs tn t =>
    simp only [inferDeclModel]
    apply keepsIgnoreBind wfsStep
    · exact keepsCheckDups wfsStep _ _ _
    · apply keepsBind wfsStep
      · exact keepsTypeNameCheckSubst wfsStep _ _ _ _ _
      · intro t'
        exact keepsRet wfsStep _
  | dexn locs cn ts =>
    simp only [inferDeclModel]
    apply keepsBind wfsStep
    · exact keepsTypeNameCheckSubstList wfsStep _ _ _ _ _
    · intro ts'
      exact keepsRet wfsStep _
  | denv _n =>
    simp only [inferDeclModel]
    exact keepsFailwith wfsStep _ _
  | dmod mn ds =>
    simp only [inferDeclModel]
    apply keepsBind wfsStep
    · exact keepsInferDeclsModelWfs ienv ds
    · intro ienv'
      exact keepsRet wfsStep _
  | dlocal lds ds =>
    simp only [inferDeclModel]
    apply keepsBind wfsStep
    · exact keepsInferDeclsModelWfs ienv lds
    · intro ienv'
      exact keepsInferDeclsModelWfs _ ds
termination_by sizeOf d

private theorem keepsInferDeclsModelWfs
    (ienv : Flapjack.Compiler.Inference.Infer.Env) (ds : List Dec) :
    Keeps WfsRel (inferDeclsModel ienv ds) := by
  cases ds with
  | nil =>
    simp only [inferDeclsModel]
    exact keepsRet wfsStep _
  | cons d ds =>
    simp only [inferDeclsModel]
    apply keepsBind wfsStep
    · exact keepsInferDeclModelWfs ienv d
    · intro ienv'
      apply keepsBind wfsStep
      · exact keepsInferDeclsModelWfs _ ds
      · intro ienv''
        exact keepsRet wfsStep _
termination_by sizeOf ds
end

/-- Original `infer_d_wfs`: declaration inference preserves well-formedness of
the substitution. The inference models are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. The theorem carries the tWfs premise.
Length note: HOL is 26 lines from the Theorem line through QED (4204-4229),
Lean is 20 lines for the theorem plus the 159-line private Wfs walk in
Structural.lean (179 lines total, about 6.9x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_d_wfs"
  (fmap_as_finite_support_relation := [InferState.subst])]
theorem inferDWfs :
    (∀ (d : Dec) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (st : InferState) (ienv' : Flapjack.Compiler.Inference.Infer.Env)
      (st' : InferState),
      inferDeclModel ienv d st = (.success ienv', st') ∧ tWfs st.subst →
      tWfs st'.subst) ∧
    ∀ (ds : List Dec) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (st : InferState) (ienv' : Flapjack.Compiler.Inference.Infer.Env)
      (st' : InferState),
      inferDeclsModel ienv ds st = (.success ienv', st') ∧ tWfs st.subst →
      tWfs st'.subst := by
  constructor
  · intro d ienv st ienv' st' h
    have hrel : WfsRel st st' :=
      keepsInferDeclModelWfs ienv d st ienv' st' h.1
    exact hrel h.2
  · intro ds ienv st ienv' st' h
    have hrel : WfsRel st st' :=
      keepsInferDeclsModelWfs ienv ds st ienv' st' h.1
    exact hrel h.2

end Flapjack.Compiler.Inference.InferProps.Structural
