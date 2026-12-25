module

public import Flapjack.AltSemantics.SmallStep
public import Flapjack.AltSemantics.Determ
public import Flapjack.EvaluateProps
public import Flapjack.NamespaceProps
public import Flapjack.SemanticPrimitivesProps.Environment
public import Flapjack.Misc.LprefixLub
public import Flapjack.EvaluateProps.DoApp
public import Flapjack.SemanticPrimitivesHOL.ApplyProps
public import Flapjack.SemanticPrimitivesHOL.ApplyFfiSame
public import Flapjack.SemanticPrimitivesHOL.StoreSource
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `smallStepPropsScript`: properties of the source smallStep semantics
-/

namespace Flapjack.AltSemantics

open Flapjack Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

private theorem estep_state_eq {σ : Type} {env env' : SemEnv Value}
    {s s' : Store Value × HolFfiState σ} {ev ev' : ExpValExn}
    {cs cs' : List SmallCtxt}
    (h : (EStepResult.estep (env, s, ev, cs) : EStepResult σ) =
      EStepResult.estep (env', s', ev', cs')) : s = s' := by
  injection h with hp
  injection hp with _ hrest
  injection hrest with hs _

private theorem estep_ffi_eq {σ : Type} {env env' : SemEnv Value}
    {s s' : Store Value × HolFfiState σ} {ev ev' : ExpValExn}
    {cs cs' : List SmallCtxt}
    (h : (EStepResult.estep (env, s, ev, cs) : EStepResult σ) =
      EStepResult.estep (env', s', ev', cs')) : s.2 = s'.2 := by
  have hs := estep_state_eq h
  rw [hs]

private theorem estep_ioEventsMono {σ : Type} {env env' : SemEnv Value}
    {s s' : Store Value × HolFfiState σ} {ev ev' : ExpValExn}
    {cs cs' : List SmallCtxt}
    (h : (EStepResult.estep (env, s, ev, cs) : EStepResult σ) =
      EStepResult.estep (env', s', ev', cs')) :
    ioEventsMonoHOL s.2 s'.2 := by
  have hffi := estep_ffi_eq h
  rw [hffi]
  exact ioEventsMonoHOL_refl _

private theorem doApp_ioEventsMono {σ : Type} (st : Store Value)
    (ffi : HolFfiState σ) (op : Op) (vs : List Value) (st' : Store Value)
    (ffi' : HolFfiState σ) (res : Result Value Value)
    (h : doApp (st, ffi) op vs = some ((st', ffi'), res)) :
    ioEventsMonoHOL ffi ffi' :=
  Flapjack.EvaluateProps.doApp_ioEventsMono st ffi op vs st' ffi' res h

private theorem smallApplication_default_ffi {σ : Type} (env : SemEnv Value)
    (st : Store Value) (ffi : HolFfiState σ) (op : Op) (vs : List Value)
    (cs : List SmallCtxt) (env' : SemEnv Value) (st' : Store Value)
    (ffi' : HolFfiState σ) (ev : ExpValExn) (cs' : List SmallCtxt)
    (hne : ∀ s : MlString, op ≠ .ffi s)
    (happ : (match doApp (st, ffi) op vs with
      | none => EStepResult.eabort Abort.typeError
      | some (s', .val v) => EStepResult.estep (env, s', .val v, cs)
      | some (s', .err (.raise v)) => EStepResult.estep (env, s', .exn v, cs)
      | some (_s', .err (.abort a)) => EStepResult.eabort a) =
        EStepResult.estep (env', (st', ffi'), ev, cs')) : ffi = ffi' := by
  cases hdo : doApp (st, ffi) op vs with
  | none =>
      simp only [hdo] at happ
      simp at happ
  | some p =>
      rcases p with ⟨sp, res⟩
      rcases sp with ⟨st0, ffi0⟩
      simp only [hdo] at happ
      have hdo' : doApp (st, ffi) op vs = some ((st0, ffi0), res) := hdo
      cases res with
      | val v =>
          have h0 : ffi0 = ffi' := estep_ffi_eq happ
          have hu : ffi = ffi0 :=
            doApp_ffi_unchanged st ffi op vs st0 ffi0 (.val v) ⟨hne, hdo'⟩
          exact hu.trans h0
      | err e =>
          cases e with
          | raise v =>
              have h0 : ffi0 = ffi' := estep_ffi_eq happ
              have hu : ffi = ffi0 :=
                doApp_ffi_unchanged st ffi op vs st0 ffi0 (.err (.raise v))
                  ⟨hne, hdo'⟩
              exact hu.trans h0
          | abort a =>
              dsimp only at happ
              simp at happ

private theorem smallApplication_default_ioEventsMono {σ : Type}
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState σ)
    (op : Op) (vs : List Value) (cs : List SmallCtxt) (env' : SemEnv Value)
    (st' : Store Value) (ffi' : HolFfiState σ) (ev : ExpValExn)
    (cs' : List SmallCtxt)
    (happ : (match doApp (st, ffi) op vs with
      | none => EStepResult.eabort Abort.typeError
      | some (s', .val v) => EStepResult.estep (env, s', .val v, cs)
      | some (s', .err (.raise v)) => EStepResult.estep (env, s', .exn v, cs)
      | some (_s', .err (.abort a)) => EStepResult.eabort a) =
        EStepResult.estep (env', (st', ffi'), ev, cs')) :
    ioEventsMonoHOL ffi ffi' := by
  cases hdo : doApp (st, ffi) op vs with
  | none =>
      simp only [hdo] at happ
      simp at happ
  | some p =>
      rcases p with ⟨sp, res⟩
      rcases sp with ⟨st0, ffi0⟩
      simp only [hdo] at happ
      have hdo' : doApp (st, ffi) op vs = some ((st0, ffi0), res) := hdo
      have hu := doApp_ioEventsMono st ffi op vs st0 ffi0 res hdo'
      cases res with
      | val v =>
          have h0 : ffi0 = ffi' := estep_ffi_eq happ
          rw [← h0]
          exact hu
      | err e =>
          cases e with
          | raise v =>
              have h0 : ffi0 = ffi' := estep_ffi_eq happ
              rw [← h0]
              exact hu
          | abort a =>
              dsimp only at happ
              simp at happ

/-- HOL `application_thm` from `smallStepPropsScript.sml` is used as the
    smallStep application definition equation. -/
private theorem smallApplication_ffi_unchanged {σ : Type} (op : Op)
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState σ)
    (vs : List Value) (cs : List SmallCtxt) (env' : SemEnv Value)
    (st' : Store Value) (ffi' : HolFfiState σ) (ev : ExpValExn)
    (cs' : List SmallCtxt) (hne : ∀ s : MlString, op ≠ .ffi s)
    (happ : smallApplication op env (st, ffi) vs cs =
      .estep (env', (st', ffi'), ev, cs')) : ffi = ffi' := by
  unfold smallApplication at happ
  cases hc : getOpClass op with
  | funApp =>
      rw [hc] at happ
      cases hop : doOpApp vs with
      | none => simp [hop] at happ
      | some p =>
          rcases p with ⟨env2, e⟩
          simp only [hop] at happ
          exact estep_ffi_eq happ
  | force =>
      rw [hc] at happ
      cases vs with
      | nil => simp at happ
      | cons v rest =>
          cases rest with
          | nil =>
              cases v with
              | litv l => simp at happ
              | conv st0 vals => simp at happ
              | closure env0 n e => simp at happ
              | recclosure env0 funs n => simp at happ
              | loc b n =>
                  cases hd : destThunk [.loc b n] st with
                  | badRef => simp [hd] at happ
                  | notThunk => simp [hd] at happ
                  | isThunk mode val =>
                      cases mode with
                      | evaluated =>
                          simp only [hd] at happ
                          exact estep_ffi_eq happ
                      | notEvaluated =>
                          simp only [hd] at happ
                          exact estep_ffi_eq happ
              | vectorv vals => simp at happ
              | env st0 id => simp at happ
          | cons w rest' => simp at happ
  | evalOp =>
      rw [hc] at happ
      exact smallApplication_default_ffi env st ffi op vs cs env' st' ffi'
        ev cs' hne happ
  | simple =>
      rw [hc] at happ
      exact smallApplication_default_ffi env st ffi op vs cs env' st' ffi'
        ev cs' hne happ

/-- HOL `application_ffi_unchanged`
    (`smallStepPropsScript.sml:1697-1709`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "application_ffi_unchanged" 1697]
theorem holApplicationFfiUnchanged {σ : Type} :
    ∀ (op : Op) (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState σ)
      (vs : List Value) (cs : List SmallCtxt) (env' : SemEnv Value)
      (st' : Store Value) (ffi' : HolFfiState σ) (ev : ExpValExn)
      (cs' : List SmallCtxt),
      (∀ s : MlString, op ≠ .ffi s) ∧
        smallApplication op env (st, ffi) vs cs =
          .estep (env', (st', ffi'), ev, cs') →
      ffi = ffi' := by
  intro op env st ffi vs cs env' st' ffi' ev cs' h
  obtain ⟨hne, happ⟩ := h
  exact smallApplication_ffi_unchanged op env st ffi vs cs env' st' ffi' ev
    cs' hne happ


private theorem smallApplication_ioEventsMono {σ : Type} (op : Op)
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState σ)
    (vs : List Value) (cs : List SmallCtxt) (env' : SemEnv Value)
    (st' : Store Value) (ffi' : HolFfiState σ) (ev : ExpValExn)
    (cs' : List SmallCtxt)
    (h : smallApplication op env (st, ffi) vs cs =
      .estep (env', (st', ffi'), ev, cs')) :
    ioEventsMonoHOL ffi ffi' := by
  unfold smallApplication at h
  cases hc : getOpClass op with
  | funApp =>
      rw [hc] at h
      cases hop : doOpApp vs with
      | none => simp [hop] at h
      | some p =>
          rcases p with ⟨env2, e⟩
          simp only [hop] at h
          exact estep_ioEventsMono h
  | force =>
      rw [hc] at h
      cases vs with
      | nil => simp at h
      | cons v rest =>
          cases rest with
          | nil =>
              cases v with
              | litv l => simp at h
              | conv st0 vals => simp at h
              | closure env0 n e => simp at h
              | recclosure env0 funs n => simp at h
              | loc b n =>
                  cases hd : destThunk [.loc b n] st with
                  | badRef => simp [hd] at h
                  | notThunk => simp [hd] at h
                  | isThunk mode val =>
                      cases mode with
                      | evaluated =>
                          simp only [hd] at h
                          exact estep_ioEventsMono h
                      | notEvaluated =>
                          simp only [hd] at h
                          exact estep_ioEventsMono h
              | vectorv vals => simp at h
              | env st0 id => simp at h
          | cons w rest' => simp at h
  | evalOp =>
      rw [hc] at h
      exact smallApplication_default_ioEventsMono env st ffi op vs cs env'
        st' ffi' ev cs' h
  | simple =>
      rw [hc] at h
      exact smallApplication_default_ioEventsMono env st ffi op vs cs env'
        st' ffi' ev cs' h

private theorem smallContinue_ioEventsMono {σ : Type}
    (s : Store Value × HolFfiState σ) (v : Value) (cs : List SmallCtxt)
    (env' : SemEnv Value) (st' : Store Value) (ffi' : HolFfiState σ)
    (ev' : ExpValExn) (cs' : List SmallCtxt)
    (h : smallContinue s v cs = .estep (env', (st', ffi'), ev', cs')) :
    ioEventsMonoHOL s.2 ffi' := by
  rcases s with ⟨st0, ffi0⟩
  change ioEventsMonoHOL ffi0 ffi'
  simp only [smallContinue, smallReturn, smallPush] at h
  case_eqs at h
  all_goals first
    | exact ioEventsMonoHOL_refl _
    | exact smallApplication_ioEventsMono _ _ _ _ _ _ _ _ _ _ _ h


private theorem smallEStep_ioEventsMono {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (ev : ExpValExn) (cs : List SmallCtxt)
    (env' : SemEnv Value) (st' : Store Value) (ffi' : HolFfiState σ)
    (ev' : ExpValExn) (cs' : List SmallCtxt)
    (h : smallEStep (env, s, ev, cs) = .estep (env', (st', ffi'), ev', cs')) :
    ioEventsMonoHOL s.2 ffi' := by
  rcases s with ⟨st0, ffi0⟩
  change ioEventsMonoHOL ffi0 ffi'
  simp only [smallEStep, smallReturn, smallPush] at h
  case_eqs at h
  all_goals first
    | exact ioEventsMonoHOL_refl _
    | exact smallContinue_ioEventsMono _ _ _ _ _ _ _ _ h
    | exact smallApplication_ioEventsMono _ _ _ _ _ _ _ _ _ _ _ h


private theorem dstep_state_eq {σ : Type} {st st' : State σ}
    {dev dev' : DeclEval} {dcs dcs' : DeclCtxt}
    (h : (DeclStepResult.dstep (st, dev, dcs) : DeclStepResult σ) =
      .dstep (st', dev', dcs')) : st = st' := by
  injection h with hp
  injection hp with hs _

private theorem dstep_ioEventsMono_same {σ : Type} {st st' : State σ}
    {dev dev' : DeclEval} {dcs dcs' : DeclCtxt}
    (h : (DeclStepResult.dstep (st, dev, dcs) : DeclStepResult σ) =
      .dstep (st', dev', dcs')) : ioEventsMonoHOL st.ffi st'.ffi := by
  have hs := dstep_state_eq h
  rw [hs]
  exact ioEventsMonoHOL_refl _

private theorem smallDeclContinue_ioEventsMono {σ : Type} (env : SemEnv Value)
    (st : State σ) (c : DeclCtxt) (st2 : State σ) (dev2 : DeclEval)
    (dcs2 : DeclCtxt)
    (h : smallDeclContinue env st c = .dstep (st2, dev2, dcs2)) :
    ioEventsMonoHOL st.ffi st2.ffi := by
  cases c with
  | nil => simp [smallDeclContinue] at h
  | cons frame rest =>
      cases frame with
      | cdmod mn env' ds =>
          cases ds with
          | nil =>
              simp only [smallDeclContinue] at h
              exact dstep_ioEventsMono_same h
          | cons d ds' =>
              simp only [smallDeclContinue] at h
              exact dstep_ioEventsMono_same h
      | cdlocalL lenv lds gds =>
          cases lds with
          | nil =>
              simp only [smallDeclContinue] at h
              exact dstep_ioEventsMono_same h
          | cons ld lds' =>
              simp only [smallDeclContinue] at h
              exact dstep_ioEventsMono_same h
      | cdlocalG lenv genv gds =>
          cases gds with
          | nil =>
              simp only [smallDeclContinue] at h
              exact dstep_ioEventsMono_same h
          | cons gd gds' =>
              simp only [smallDeclContinue] at h
              exact dstep_ioEventsMono_same h

private theorem smallDeclStep_expVal_rest_ioEventsMono {σ : Type}
    (env : SemEnv Value) (st : State σ) (ev : ExpValExn)
    (ec : List SmallCtxt) (locs : Locs) (p : Pat) (c : DeclCtxt)
    (st2 : State σ) (dev2 : DeclEval) (c2 : DeclCtxt)
    (h : (match smallEStep (env, (st.refs, st.ffi), ev, ec) with
      | .estep (env', s', ev', ec') =>
          DeclStepResult.dstep ({ st with refs := s'.1, ffi := s'.2 },
            .expVal env' ev' ec' locs p, c)
      | .eabort a => DeclStepResult.dabort a
      | .estuck => DeclStepResult.ddone) =
        DeclStepResult.dstep (st2, dev2, c2)) :
    ioEventsMonoHOL st.ffi st2.ffi := by
  cases hstep : smallEStep (env, (st.refs, st.ffi), ev, ec) with
  | estep payload =>
      rcases payload with ⟨env0, s0, ev0, ec0⟩
      rcases s0 with ⟨st0, ffi0⟩
      rw [hstep] at h
      dsimp only at h
      have hs := dstep_state_eq h
      have hffi : ffi0 = st2.ffi := by
        have hf := congrArg State.ffi hs
        simpa using hf
      have hmono := smallEStep_ioEventsMono env (st.refs, st.ffi) ev ec
        env0 st0 ffi0 ev0 ec0 hstep
      rw [← hffi]
      exact hmono
  | eabort a =>
      rw [hstep] at h
      dsimp only at h
      cases h
  | estuck =>
      rw [hstep] at h
      dsimp only at h
      cases h

private theorem smallDeclStep_ioEventsMono {σ : Type} (env : SemEnv Value)
    (dst1 dst2 : SmallDeclState σ)
    (h : smallDeclStep env dst1 = .dstep dst2) :
    ioEventsMonoHOL dst1.1.ffi dst2.1.ffi := by
  rcases dst1 with ⟨st, dev, c⟩
  rcases dst2 with ⟨st2, dev2, c2⟩
  change ioEventsMonoHOL st.ffi st2.ffi
  simp only [smallDeclStep] at h
  case_eqs at h
  all_goals first
    | exact ioEventsMonoHOL_refl _
    | exact smallDeclContinue_ioEventsMono _ _ _ _ _ _ h
    | exact smallEStep_ioEventsMono _ _ _ _ _ _ _ _ _ (by assumption)

/-- HOL `io_events_mono_decl_step`
    (`smallStepPropsScript.sml:1805-1813`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "io_events_mono_decl_step" 1805]
theorem holIoEventsMonoDeclStep {σ : Type} (env : SemEnv Value)
    (dst1 dst2 : SmallDeclState σ) :
    smallDeclStep env dst1 = .dstep dst2 →
      ioEventsMonoHOL dst1.1.ffi dst2.1.ffi := by
  intro h
  exact smallDeclStep_ioEventsMono env dst1 dst2 h

/-- HOL `Inductive small_eval_decs`
    (`smallStepPropsScript.sml:1084-1093`): evaluation of a top-level
    declaration list in the small-step declaration semantics. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs" 1084]
inductive SmallEvalDecs {σ : Type} :
    SemEnv Value → State σ → List Dec →
    State σ × Result (SemEnv Value) Value → Prop where
  | nil (benv : SemEnv Value) (st : State σ) :
      SmallEvalDecs benv st [] (st, .val emptyDecEnv)
  | consVal {benv d ds env r st st' st''} :
      smallEvalDec benv (st, .decl d, []) (st', .val env) →
      SmallEvalDecs (extendDecEnv env benv) st' ds (st'', r) →
      SmallEvalDecs benv st (d :: ds) (st'', combineDecResult env r)
  | consErr {benv d ds e st st'} :
      smallEvalDec benv (st, .decl d, []) (st', .err e) →
      SmallEvalDecs benv st (d :: ds) (st', .err e)

private theorem smallApplication_ne_estuck_step {σ : Type} (op : Op)
    (env : SemEnv Value) (s : Store Value × HolFfiState σ) (vs : List Value)
    (c : List SmallCtxt) : smallApplication op env s vs c ≠ .estuck := by
  unfold smallApplication
  cases getOpClass op with
  | funApp =>
      cases doOpApp vs with
      | none => simp
      | some p =>
          cases p with
          | mk env' e => simp
  | force =>
      cases vs with
      | nil => simp
      | cons v rest =>
          cases rest with
          | nil =>
              cases v with
              | litv l => simp
              | conv st vals => simp
              | closure env' n e => simp
              | recclosure env' funs n => simp
              | loc b n =>
                  cases hd : destThunk [.loc b n] s.1 with
                  | badRef => simp [hd]
                  | notThunk => simp [hd]
                  | isThunk mode val =>
                      cases mode with
                      | evaluated => simp [hd]
                      | notEvaluated => simp [hd]
              | vectorv vals => simp
              | env st id => simp
          | cons w rest' => simp
  | evalOp =>
      cases doApp s op vs with
      | none => simp
      | some p =>
          cases p with
          | mk sp r =>
              cases r with
              | val v => simp [smallReturn]
              | err e =>
                  cases e with
                  | raise v => simp
                  | abort a => simp
  | simple =>
      cases doApp s op vs with
      | none => simp
      | some p =>
          cases p with
          | mk sp r =>
              cases r with
              | val v => simp [smallReturn]
              | err e =>
                  cases e with
                  | raise v => simp
                  | abort a => simp

private theorem smallContinue_eq_estuck_step {σ : Type}
    (s : Store Value × HolFfiState σ) (v : Value) (cs : List SmallCtxt) :
    smallContinue s v cs = .estuck ↔ cs = [] := by
  constructor
  · intro h
    simp only [smallContinue, smallReturn, smallPush] at h
    case_eqs at h
    · rfl
    · exact absurd h (smallApplication_ne_estuck_step _ _ _ _ _)
  · intro hc
    cases hc
    simp [smallContinue]

private theorem smallEStep_exp_ne_estuck_step {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (c : List SmallCtxt) :
    smallEStep (env, s, .exp e, c) ≠ .estuck := by
  cases e with
  | lit l =>
      simp [smallEStep, smallReturn]
  | raise e =>
      simp [smallEStep, smallPush]
  | handle e pes =>
      simp [smallEStep, smallPush]
  | con n es =>
      by_cases hc : doConCheck env.c n es.length = true
      · cases hr : es.reverse with
        | nil =>
            cases hb : buildConv env.c n [] with
            | none =>
                simp [smallEStep, hc, hr, hb]
            | some v =>
                simp [smallEStep, hc, hr, hb, smallReturn]
        | cons e es' =>
            simp [smallEStep, hc, hr, smallPush]
      · simp [smallEStep, hc]
  | var n =>
      cases h : nsLookup env.v n with
      | none =>
          simp [smallEStep, h]
      | some v =>
          simp [smallEStep, h, smallReturn]
  | fn n e =>
      simp [smallEStep, smallReturn]
  | app op es =>
      cases h : es.reverse with
      | nil =>
          simp [smallEStep, h, smallApplication_ne_estuck_step]
      | cons e es' =>
          simp [smallEStep, h, smallPush]
  | log l e1 e2 =>
      simp [smallEStep, smallPush]
  | if_ e1 e2 e3 =>
      simp [smallEStep, smallPush]
  | mat e pes =>
      simp [smallEStep, smallPush]
  | let_ n e1 e2 =>
      simp [smallEStep, smallPush]
  | letrec funs e =>
      by_cases hd : (funs.map Prod.fst).Nodup
      · simp [smallEStep, hd]
      · simp [smallEStep, hd]
  | tannot e t =>
      simp [smallEStep, smallPush]
  | lannot e l =>
      simp [smallEStep, smallPush]

private theorem smallEStep_exn_eq_estuck_step {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (v : Value) (c : List SmallCtxt) :
    smallEStep (env, s, .exn v, c) = .estuck ↔ c = [] := by
  constructor
  · intro h
    cases c with
    | nil => rfl
    | cons frame rest =>
        cases frame with
        | mk f env' =>
            cases f
            all_goals simp [smallEStep] at h
  · intro hc
    subst hc
    simp [smallEStep]

private theorem smallEStep_estuck_iff_step {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (ev : ExpValExn) (c : List SmallCtxt) :
    smallEStep (env, s, ev, c) = .estuck ↔
      (∃ v, ev = .val v ∧ c = []) ∨ (∃ v, ev = .exn v ∧ c = []) := by
  cases ev with
  | val v =>
      simp [smallEStep, smallContinue_eq_estuck_step]
  | exp e =>
      constructor
      · intro h
        exact False.elim (smallEStep_exp_ne_estuck_step env s e c h)
      · rintro (⟨v, hv, _⟩ | ⟨v, hv, _⟩)
        · cases hv
        · cases hv
  | exn v =>
      simp [smallEStep_exn_eq_estuck_step]

/-- HOL `decl_step_to_Ddone`
    (`smallStepPropsScript.sml:1106-1119`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_to_Ddone" 1106]
theorem holDeclStepToDdone {σ : Type} (env : SemEnv Value) (st : State σ)
    (dev : DeclEval) (ds : List DeclCtxtFrame) :
    smallDeclStep env (st, dev, ds) = .ddone ↔
      ∃ e, dev = .env e ∧ ds = [] := by
  cases dev with
  | decl d =>
      cases d with
      | dlet locs p e =>
          simp only [smallDeclStep]
          split
          · simp
          · simp
      | dletrec locs funs =>
          simp only [smallDeclStep]
          split
          · simp
          · simp
      | dtype locs tds =>
          simp only [smallDeclStep]
          split
          · simp
          · simp
      | dtabbrev locs tvs n t =>
          simp [smallDeclStep]
      | dexn locs cn ts =>
          simp [smallDeclStep]
      | dmod mn ds' =>
          simp [smallDeclStep]
      | dlocal lds gds =>
          simp [smallDeclStep]
      | denv n =>
          simp only [smallDeclStep]
          cases h : declareEnv st.evalState (collapseEnv env ds) with
          | none => simp
          | some res =>
              rcases res with ⟨x, es'⟩
              simp
  | env e =>
      cases ds with
      | nil => simp [smallDeclStep, smallDeclContinue]
      | cons frame rest =>
          cases frame with
          | cdmod mn env' ds' =>
              cases ds'
              · simp [smallDeclStep, smallDeclContinue]
              · simp [smallDeclStep, smallDeclContinue]
          | cdlocalL lenv lds gds =>
              cases lds
              · simp [smallDeclStep, smallDeclContinue]
              · simp [smallDeclStep, smallDeclContinue]
          | cdlocalG lenv genv gds =>
              cases gds
              · simp [smallDeclStep, smallDeclContinue]
              · simp [smallDeclStep, smallDeclContinue]
  | expVal env0 ev ec locs p =>
      cases ec with
      | nil =>
          cases ev with
          | val v =>
              by_cases hb : (patBindings p).Nodup
              · simp only [smallDeclStep, hb, ite_true]
                cases hp : pmatch (collapseEnv env ds).c st.refs p v [] with
                | typeError => simp
                | noMatch => simp
                | «match» newVals => simp
              · simp [smallDeclStep, hb]
          | exn v => simp [smallDeclStep]
          | exp e =>
              simp only [smallDeclStep]
              cases hstep : smallEStep (env0, (st.refs, st.ffi), .exp e, []) with
              | estep p => simp
              | eabort a => simp
              | estuck =>
                  exact absurd hstep
                    (smallEStep_exp_ne_estuck_step env0 (st.refs, st.ffi) e [])
      | cons frame rest =>
          simp only [smallDeclStep]
          cases hstep : smallEStep (env0, (st.refs, st.ffi), ev, frame :: rest) with
          | estep p => simp
          | eabort a => simp
          | estuck =>
              have hiff := smallEStep_estuck_iff_step env0 (st.refs, st.ffi) ev
                (frame :: rest)
              have hc : (frame :: rest) ≠ [] := by simp
              rcases hiff.mp hstep with ⟨v, hv, hnil⟩ | ⟨v, hv, hnil⟩
              · exact absurd hnil hc
              · exact absurd hnil hc

private theorem estep_inj_eq {σ : Type} {env env' : SemEnv Value}
    {s s' : Store Value × HolFfiState σ} {ev ev' : ExpValExn}
    {cs cs' : List SmallCtxt} :
    ((EStepResult.estep (env, s, ev, cs) : EStepResult σ) =
      EStepResult.estep (env', s', ev', cs')) ↔
      env = env' ∧ s = s' ∧ ev = ev' ∧ cs = cs' := by
  constructor
  · intro h
    injection h with hp
    injection hp with henv hrest
    injection hrest with hs hrest2
    injection hrest2 with hev hcs
    exact ⟨henv, hs, hev, hcs⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private theorem doApp_ffi_changed_result {σ : Type} (st : Store Value)
    (ffi : HolFfiState σ) (s : MlString) (conf : MlString) (b : Bool)
    (lnum : Nat) (ws : List (BitVec 8)) (ffiSt : σ)
    (ws' : List (BitVec 8)) (st' : Store Value) (ffi' : HolFfiState σ)
    (res : Result Value Value)
    (hne : s ≠ MlString.implode [])
    (hstore : storeLookup lnum st = some (.w8array ws))
    (hor : ffi.oracle (.extCall s) ffi.ffiState conf.explode ws = .ret ffiSt ws')
    (hlen : ws.length = ws'.length)
    (hdo : doApp (st, ffi) (.ffi s) [.litv (.strLit conf), .loc b lnum] =
      some ((st', ffi'), res)) :
    res = .val (.conv none []) := by
  have hname : (.extCall s : HolFfiName) ≠ .extCall (MlString.implode []) := by
    intro hc
    injection hc with hs
    exact hne hs
  have hlook : storeLookup lnum st = some (.w8array ws) := hstore
  have hcall : callFFIHOL ffi (.extCall s) conf.explode ws =
      .ret { ffi with
        ffiState := ffiSt
        ioEvents := ffi.ioEvents ++
          [{ name := .extCall s, configuration := conf.explode,
             bytes := ws.zip ws' }] } ws' := by
    unfold callFFIHOL
    rw [ite_eq_right hname]
    rw [hor]
    simp only
    rw [ite_eq_left hlen.symm]
  have hassign : storeAssign lnum (.w8array ws') st =
      some (st.set lnum (.w8array ws')) := by
    rw [storeAssign_source]
    have hlen_lt : lnum < st.length := by
      rw [storeLookup_source] at hstore
      by_cases h : lnum < st.length
      · exact h
      · simp [h] at hstore
    have hidx : st[lnum] = .w8array ws := by
      rw [storeLookup_source] at hstore
      simp only [dite_eq_left hlen_lt, Option.some.injEq] at hstore
      exact hstore
    rw [dite_eq_left hlen_lt]
    rw [hidx]
    rfl
  unfold doApp doAppNumericCore doAppBasic at hdo
  simp only [Option.getD_some, hstore, hcall, hassign, Bind.bind,
    Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hdo
  exact hdo.2.symm

private theorem smallApplication_ffi_changed {σ : Type} (op : Op)
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState σ)
    (vs : List Value) (cs : List SmallCtxt) (env' : SemEnv Value)
    (st' : Store Value) (ffi' : HolFfiState σ) (ev' : ExpValExn)
    (cs' : List SmallCtxt)
    (h : smallApplication op env (st, ffi) vs cs =
      .estep (env', (st', ffi'), ev', cs'))
    (hne : ffi ≠ ffi') :
    ∃ (s : MlString) (conf : MlString) (b : Bool) (lnum : Nat)
      (ws : List (BitVec 8)) (ffiSt : σ) (ws' : List (BitVec 8)),
      op = .ffi s ∧
      vs = [.litv (.strLit conf), .loc b lnum] ∧
      env' = env ∧
      ev' = .val (.conv none []) ∧
      cs' = cs ∧
      storeLookup lnum st = some (.w8array ws) ∧
      s ≠ MlString.implode [] ∧
      ffi.oracle (.extCall s) ffi.ffiState conf.explode ws = .ret ffiSt ws' ∧
      ws.length = ws'.length ∧
      st' = st.set lnum (.w8array ws') ∧
      ffi'.oracle = ffi.oracle ∧
      ffi'.ffiState = ffiSt ∧
      ffi'.ioEvents = ffi.ioEvents ++
        [{ name := .extCall s, configuration := conf.explode, bytes := ws.zip ws' }] := by
  simp only [smallApplication, smallReturn] at h
  case_eqs at h
  · rename_i _ _ _ _ v heq
    obtain ⟨s, conf, lnum, ws, ffiSt, ws', b, hop, hvs, hlook, hsne,
      hor, hlen, hset, hor', hffiS, hio⟩ :=
      doApp_ffi_changed st ffi op vs st' ffi' (.val v) ⟨heq, hne⟩
    have hv : v = .conv none [] := by
      have hval := doApp_ffi_changed_result st ffi s conf b lnum ws ffiSt ws'
        st' ffi' (.val v) hsne hlook hor hlen (by
          simpa only [hop, hvs] using heq)
      exact (Result.val.injEq _ _).mp hval
    refine ⟨s, conf, b, lnum, ws, ffiSt, ws', hop, hvs, rfl, ?_, rfl,
      hlook, hsne, hor, hlen, hset, hor', hffiS, hio⟩
    rw [hv]
  · rename_i _ _ _ _ v heq
    obtain ⟨s, conf, lnum, ws, ffiSt, ws', b, hop, hvs, hlook, hsne,
      hor, hlen, hset, hor', hffiS, hio⟩ :=
      doApp_ffi_changed st ffi op vs st' ffi' (.err (.raise v))
        ⟨heq, hne⟩
    have hres := doApp_ffi_changed_result st ffi s conf b lnum ws ffiSt ws'
      st' ffi' (.err (.raise v)) hsne hlook hor hlen (by
        simpa only [hop, hvs] using heq)
    simp at hres

private theorem smallContinue_ffi_changed {σ : Type} (st0 : Store Value)
    (ffi0 : HolFfiState σ) (v : Value) (cs : List SmallCtxt)
    (env' : SemEnv Value) (st' : Store Value) (ffi' : HolFfiState σ)
    (ev' : ExpValExn) (cs' : List SmallCtxt)
    (h : smallContinue (st0, ffi0) v cs = .estep (env', (st', ffi'), ev', cs'))
    (hne : ffi0 ≠ ffi') :
    ∃ (s conf : MlString) (lnum : Nat) (ccs : List SmallCtxt)
      (ws : List (BitVec 8)) (ffiSt : σ) (ws' : List (BitVec 8))
      (b : Bool),
      v = .litv (.strLit conf) ∧
      cs = ((.capp (.ffi s) [.loc b lnum] () [], env') :: ccs) ∧
      storeLookup lnum st0 = some (.w8array ws) ∧
      s ≠ MlString.implode [] ∧
      ffi0.oracle (.extCall s) ffi0.ffiState conf.explode ws = .ret ffiSt ws' ∧
      ws.length = ws'.length ∧
      ev' = .val (.conv none []) ∧
      cs' = ccs ∧
      st' = st0.set lnum (.w8array ws') ∧
      ffi'.oracle = ffi0.oracle ∧
      ffi'.ffiState = ffiSt ∧
      ffi'.ioEvents = ffi0.ioEvents ++
        [{ name := .extCall s, configuration := conf.explode,
           bytes := ws.zip ws' }] := by
  simp only [smallContinue, smallReturn, smallPush] at h
  case_eqs at h
  obtain ⟨s, conf, b, lnum, ws, ffiSt, ws', hop, hvs, henv, hev, hrest,
    hlook, hsne, hor, hlen, hset, hor', hffiS, hio⟩ :=
    smallApplication_ffi_changed _ _ _ _ _ _ _ _ _ _ _ h hne
  injection hvs with hv hvs'
  refine ⟨s, conf, lnum, _, ws, ffiSt, ws', b, hv, ?_, hlook, hsne,
    hor, hlen, hev, hrest, hset, hor', hffiS, hio⟩
  simp only [hop, hvs', henv]

/-- HOL `e_step_ffi_changed`
    (`smallStepPropsScript.sml:1711-1752`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_ffi_changed" 1711]
theorem holEStepFfiChanged {σ : Type} :
    ∀ (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState σ)
      (ev : ExpValExn) (cs : List SmallCtxt) (ffi' : HolFfiState σ)
      (env' : SemEnv Value) (st' : Store Value) (ev' : ExpValExn)
      (cs' : List SmallCtxt),
      smallEStep (env, (st, ffi), ev, cs) =
          .estep (env', (st', ffi'), ev', cs') ∧
        ffi ≠ ffi' →
      ∃ (s conf : MlString) (lnum : Nat) (ccs : List SmallCtxt)
        (ws : List (BitVec 8)) (ffiSt : σ) (ws' : List (BitVec 8))
        (b : Bool),
        ev = .val (.litv (.strLit conf)) ∧
        cs = ((.capp (.ffi s) [.loc b lnum] () [], env') :: ccs) ∧
        storeLookup lnum st = some (.w8array ws) ∧
        s ≠ MlString.implode [] ∧
        ffi.oracle (.extCall s) ffi.ffiState conf.explode ws = .ret ffiSt ws' ∧
        ws.length = ws'.length ∧
        ev' = .val (.conv none []) ∧
        cs' = ccs ∧
        st' = st.set lnum (.w8array ws') ∧
        ffi'.oracle = ffi.oracle ∧
        ffi'.ffiState = ffiSt ∧
        ffi'.ioEvents = ffi.ioEvents ++
          [{ name := .extCall s, configuration := conf.explode,
             bytes := ws.zip ws' }] := by
  intro env st ffi ev cs ffi' env' st' ev' cs' h
  obtain ⟨hstep, hne⟩ := h
  simp only [smallEStep, smallReturn, smallPush] at hstep
  case_eqs at hstep
  · simpa only [ExpValExn.val.injEq] using
      smallContinue_ffi_changed _ _ _ _ _ _ _ _ _ hstep hne
  · obtain ⟨s, conf, b, lnum, ws, ffiSt, ws', hop, hvs, henv, hev, hrest,
      hlook, hsne, hor, hlen, hset, hor', hffiS, hio⟩ :=
      smallApplication_ffi_changed _ _ _ _ _ _ _ _ _ _ _ hstep hne
    simp at hvs

private theorem dstep_parts_eq {σ : Type} {st st' : State σ}
    {dev dev' : DeclEval} {dcs dcs' : DeclCtxt}
    (h : (.dstep (st, dev, dcs) : DeclStepResult σ) =
      .dstep (st', dev', dcs')) :
    dev = dev' ∧ dcs = dcs' := by
  injection h with hp
  injection hp with _ hrest
  injection hrest with hdev hdcs
  exact ⟨hdev, hdcs⟩

private theorem smallDeclContinue_state_eq {σ : Type} (env : SemEnv Value)
    (st : State σ) (c : DeclCtxt) (st2 : State σ) (dev2 : DeclEval)
    (dcs2 : DeclCtxt)
    (h : smallDeclContinue env st c = .dstep (st2, dev2, dcs2)) :
    st = st2 := by
  cases c with
  | nil => simp [smallDeclContinue] at h
  | cons frame rest =>
      cases frame with
      | cdmod mn env' ds =>
          cases ds with
          | nil =>
              simp only [smallDeclContinue] at h
              exact dstep_state_eq h
          | cons d ds' =>
              simp only [smallDeclContinue] at h
              exact dstep_state_eq h
      | cdlocalL lenv lds gds =>
          cases lds with
          | nil =>
              simp only [smallDeclContinue] at h
              exact dstep_state_eq h
          | cons ld lds' =>
              simp only [smallDeclContinue] at h
              exact dstep_state_eq h
      | cdlocalG lenv genv gds =>
          cases gds with
          | nil =>
              simp only [smallDeclContinue] at h
              exact dstep_state_eq h
          | cons gd gds' =>
              simp only [smallDeclContinue] at h
              exact dstep_state_eq h

private theorem smallDeclStep_decl_ffi_eq {σ : Type}
    (benv : SemEnv Value) (st : State σ) (d : Dec) (dcs : DeclCtxt)
    (st' : State σ) (dev' : DeclEval) (dcs' : DeclCtxt)
    (h : smallDeclStep benv (st, .decl d, dcs) = .dstep (st', dev', dcs')) :
    st'.ffi = st.ffi := by
  cases d with
  | dlet locs p e =>
      simp only [smallDeclStep] at h
      split at h
      · exact congrArg State.ffi (dstep_state_eq h).symm
      · simp at h
  | dletrec locs funs =>
      simp only [smallDeclStep] at h
      split at h
      · exact congrArg State.ffi (dstep_state_eq h).symm
      · simp at h
  | dtype locs tds =>
      simp only [smallDeclStep] at h
      split at h
      · rw [← dstep_state_eq h]
      · simp at h
  | dtabbrev locs tvs n t =>
      simp only [smallDeclStep] at h
      exact congrArg State.ffi (dstep_state_eq h).symm
  | dexn locs cn ts =>
      simp only [smallDeclStep] at h
      rw [← dstep_state_eq h]
  | dmod mn ds =>
      simp only [smallDeclStep] at h
      exact congrArg State.ffi (dstep_state_eq h).symm
  | dlocal lds gds =>
      simp only [smallDeclStep] at h
      exact congrArg State.ffi (dstep_state_eq h).symm
  | denv n =>
      simp only [smallDeclStep] at h
      cases hdecl : declareEnv st.evalState (collapseEnv benv dcs) with
      | none => simp [hdecl] at h
      | some res =>
          rcases res with ⟨x, es'⟩
          simp only [hdecl] at h
          rw [← dstep_state_eq h]

private theorem smallDeclStep_expVal_estep_finish {σ : Type}
    (st : State σ) (env0 : SemEnv Value) (ev : ExpValExn)
    (ec : List SmallCtxt) (locs0 : Locs) (pat0 : Pat)
    (dcs : List DeclCtxtFrame) (env1 : SemEnv Value)
    (refs1 : Store Value) (ffi1 : HolFfiState σ) (ev1 : ExpValExn)
    (cs1 : List SmallCtxt) (st' : State σ) (dev' : DeclEval)
    (dcs' : List DeclCtxtFrame)
    (hsm : smallEStep (env0, (st.refs, st.ffi), ev, ec) =
      .estep (env1, (refs1, ffi1), ev1, cs1))
    (hstep : (DeclStepResult.dstep
        ({ st with refs := refs1, ffi := ffi1 },
          .expVal env1 ev1 cs1 locs0 pat0, dcs) : DeclStepResult σ) =
      .dstep (st', dev', dcs'))
    (hne : st.ffi ≠ st'.ffi) :
    ∃ (env : SemEnv Value) (conf s : MlString) (lnum : Nat)
      (env' : SemEnv Value) (ccs : List SmallCtxt) (locs : Locs)
      (pat : Pat) (ws : List (BitVec 8)) (ffiSt : σ)
      (ws' : List (BitVec 8)) (b : Bool),
      (.expVal env0 ev ec locs0 pat0 : DeclEval) =
        .expVal env (.val (.litv (.strLit conf)))
          ((.capp (.ffi s) [.loc b lnum] () [], env') :: ccs) locs pat ∧
      storeLookup lnum st.refs = some (.w8array ws) ∧
      s ≠ MlString.implode [] ∧
      st.ffi.oracle (.extCall s) st.ffi.ffiState conf.explode ws =
        .ret ffiSt ws' ∧
      ws.length = ws'.length ∧
      dev' = .expVal env' (.val (.conv none [])) ccs locs pat ∧
      st' = { st with
        refs := st.refs.set lnum (.w8array ws')
        ffi :=
          { oracle := st.ffi.oracle
            ffiState := ffiSt
            ioEvents := st.ffi.ioEvents ++
              [{ name := .extCall s, configuration := conf.explode,
                 bytes := ws.zip ws' }] } } ∧
      dcs = dcs' := by
  have hstate : ({ st with refs := refs1, ffi := ffi1 } : State σ) = st' :=
    dstep_state_eq hstep
  have hst_ffi : st'.ffi = ffi1 := by
    rw [← hstate]
  have hffi_ne : st.ffi ≠ ffi1 := by
    intro hc
    exact hne (hc.trans hst_ffi.symm)
  obtain ⟨s, conf, lnum, ccs, ws, ffiSt, ws', b, hev, hec, hlook, hsne,
      hor, hlen, hev1, hcs1, hrefs1, hor1, hffi1S, hio1⟩ :=
    holEStepFfiChanged env0 st.refs st.ffi ev ec ffi1 env1 refs1 ev1 cs1
      ⟨hsm, hffi_ne⟩
  have hparts := dstep_parts_eq hstep
  have hdev : (.expVal env1 ev1 cs1 locs0 pat0 : DeclEval) = dev' := hparts.1
  have hdcs : dcs = dcs' := hparts.2
  have hffi1_eq : ffi1 = { st.ffi with
      ffiState := ffiSt
      ioEvents := st.ffi.ioEvents ++
        [{ name := .extCall s, configuration := conf.explode,
           bytes := ws.zip ws' }] } := by
    cases ffi1
    simp_all
  have hdev0 : (.expVal env0 ev ec locs0 pat0 : DeclEval) =
      .expVal env0 (.val (.litv (.strLit conf)))
        ((.capp (.ffi s) [.loc b lnum] () [], env1) :: ccs) locs0 pat0 := by
    rw [hev, hec]
  have hdev' : dev' = .expVal env1 (.val (.conv none [])) ccs locs0 pat0 := by
    rw [← hdev, hev1, hcs1]
  have hst_eq : st' = { st with
      refs := st.refs.set lnum (.w8array ws')
      ffi := { st.ffi with
        ffiState := ffiSt
        ioEvents := st.ffi.ioEvents ++
          [{ name := .extCall s, configuration := conf.explode,
             bytes := ws.zip ws' }] } } := by
    rw [← hstate, hrefs1, hffi1_eq]
  exact ⟨env0, conf, s, lnum, env1, ccs, locs0, pat0, ws, ffiSt, ws', b,
    hdev0, hlook, hsne, hor, hlen, hdev', hst_eq, hdcs⟩

/-- HOL `decl_step_ffi_changed`
    (`smallStepPropsScript.sml:1754-1788`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_ffi_changed" 1754]
theorem holDeclStepFfiChanged {σ : Type} :
    ∀ (benv : SemEnv Value) (st : State σ) (dev : DeclEval)
      (dcs : List DeclCtxtFrame) (st' : State σ) (dev' : DeclEval)
      (dcs' : List DeclCtxtFrame),
      smallDeclStep benv (st, dev, dcs) = .dstep (st', dev', dcs') ∧
        st.ffi ≠ st'.ffi →
      ∃ (env : SemEnv Value) (conf s : MlString) (lnum : Nat)
        (env' : SemEnv Value) (ccs : List SmallCtxt) (locs : Locs)
        (pat : Pat) (ws : List (BitVec 8)) (ffiSt : σ)
        (ws' : List (BitVec 8)) (b : Bool),
        dev = .expVal env (.val (.litv (.strLit conf)))
          ((.capp (.ffi s) [.loc b lnum] () [], env') :: ccs) locs pat ∧
        storeLookup lnum st.refs = some (.w8array ws) ∧
        s ≠ MlString.implode [] ∧
        st.ffi.oracle (.extCall s) st.ffi.ffiState conf.explode ws =
          .ret ffiSt ws' ∧
        ws.length = ws'.length ∧
        dev' = .expVal env' (.val (.conv none [])) ccs locs pat ∧
        st' = { st with
          refs := st.refs.set lnum (.w8array ws')
          ffi := { st.ffi with
            ffiState := ffiSt
            ioEvents := st.ffi.ioEvents ++
              [{ name := .extCall s, configuration := conf.explode,
                 bytes := ws.zip ws' }] } } ∧
        dcs = dcs' := by
  intro benv st dev dcs st' dev' dcs' h
  obtain ⟨hstep, hne⟩ := h
  cases dev with
  | decl d =>
      have hffi := smallDeclStep_decl_ffi_eq benv st d dcs st' dev' dcs' hstep
      exact absurd hffi.symm hne
  | env e =>
      simp only [smallDeclStep] at hstep
      have hst := smallDeclContinue_state_eq e st dcs st' dev' dcs' hstep
      exact absurd (congrArg State.ffi hst) hne
  | expVal env0 ev ec locs pat =>
      cases ev with
      | val v =>
          cases ec with
          | nil =>
              by_cases hb : (patBindings pat).Nodup
              · simp only [smallDeclStep, hb, ite_true] at hstep
                cases hp : pmatch (collapseEnv benv dcs).c st.refs pat v [] with
                | typeError => simp [hp] at hstep
                | noMatch => simp [hp] at hstep
                | «match» newVals =>
                    simp only [hp] at hstep
                    exact absurd (congrArg State.ffi (dstep_state_eq hstep)) hne
              · simp [smallDeclStep, hb] at hstep
          | cons frame rest =>
              simp only [smallDeclStep] at hstep
              cases hsm : smallEStep (env0, (st.refs, st.ffi), .val v,
                  frame :: rest) with
              | estep p =>
                  rcases p with ⟨env1, s1, ev1, cs1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp only [hsm] at hstep
                  simpa using smallDeclStep_expVal_estep_finish st env0 (.val v)
                    (frame :: rest) locs pat dcs env1 refs1 ffi1 ev1 cs1
                    st' dev' dcs' hsm hstep hne
              | eabort a => simp [hsm] at hstep
              | estuck => simp [hsm] at hstep
      | exn v =>
          cases ec with
          | nil => simp [smallDeclStep] at hstep
          | cons frame rest =>
              simp only [smallDeclStep] at hstep
              cases hsm : smallEStep (env0, (st.refs, st.ffi), .exn v,
                  frame :: rest) with
              | estep p =>
                  rcases p with ⟨env1, s1, ev1, cs1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp only [hsm] at hstep
                  simpa using smallDeclStep_expVal_estep_finish st env0 (.exn v)
                    (frame :: rest) locs pat dcs env1 refs1 ffi1 ev1 cs1
                    st' dev' dcs' hsm hstep hne
              | eabort a => simp [hsm] at hstep
              | estuck => simp [hsm] at hstep
      | exp e =>
          cases ec with
          | nil =>
              simp only [smallDeclStep] at hstep
              cases hsm : smallEStep (env0, (st.refs, st.ffi), .exp e, []) with
              | estep p =>
                  rcases p with ⟨env1, s1, ev1, cs1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp only [hsm] at hstep
                  simpa using smallDeclStep_expVal_estep_finish st env0 (.exp e) []
                    locs pat dcs env1 refs1 ffi1 ev1 cs1 st' dev' dcs'
                    hsm hstep hne
              | eabort a => simp [hsm] at hstep
              | estuck => simp [hsm] at hstep
          | cons frame rest =>
              simp only [smallDeclStep] at hstep
              cases hsm : smallEStep (env0, (st.refs, st.ffi), .exp e,
                  frame :: rest) with
              | estep p =>
                  rcases p with ⟨env1, s1, ev1, cs1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp only [hsm] at hstep
                  simpa using smallDeclStep_expVal_estep_finish st env0 (.exp e)
                    (frame :: rest) locs pat dcs env1 refs1 ffi1 ev1 cs1
                    st' dev' dcs' hsm hstep hne
              | eabort a => simp [hsm] at hstep
              | estuck => simp [hsm] at hstep

private theorem smallApplication_append_estep {σ : Type} (op : Op)
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState σ)
    (vs : List Value) (c c'' : List SmallCtxt) (env' : SemEnv Value)
    (st' : Store Value) (ffi' : HolFfiState σ) (ev' : ExpValExn)
    (cs' : List SmallCtxt)
    (h : smallApplication op env (st, ffi) vs c =
      .estep (env', (st', ffi'), ev', cs')) :
    smallApplication op env (st, ffi) vs (c ++ c'') =
      .estep (env', (st', ffi'), ev', cs' ++ c'') := by
  unfold smallApplication at h
  case_eqs at h
  all_goals simp_all [smallApplication, smallReturn]

private theorem smallApplication_append_eabort {σ : Type} (op : Op)
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState σ)
    (vs : List Value) (c c'' : List SmallCtxt) (a : Abort)
    (h : smallApplication op env (st, ffi) vs c = .eabort a) :
    smallApplication op env (st, ffi) vs (c ++ c'') = .eabort a := by
  unfold smallApplication at h
  case_eqs at h
  all_goals simp_all [smallApplication]

private theorem smallContinue_append_estep {σ : Type}
    (st : Store Value) (ffi : HolFfiState σ) (v : Value)
    (c c'' : List SmallCtxt) (env' : SemEnv Value) (st' : Store Value)
    (ffi' : HolFfiState σ) (ev' : ExpValExn) (cs' : List SmallCtxt)
    (h : smallContinue (st, ffi) v c = .estep (env', (st', ffi'), ev', cs')) :
    smallContinue (st, ffi) v (c ++ c'') =
      .estep (env', (st', ffi'), ev', cs' ++ c'') := by
  cases c with
  | nil => simp [smallContinue] at h
  | cons frame rest =>
      rcases frame with ⟨f, env⟩
      cases f with
      | craise _ =>
          simp only [smallContinue] at h
          cases h
          simp [smallContinue]
      | chandle _ _ =>
          simp only [smallContinue, smallReturn] at h
          cases h
          simp [smallContinue, smallReturn]
      | capp op vs _ es =>
          cases es with
          | nil =>
              simp only [smallContinue] at h
              exact smallApplication_append_estep op env st ffi (v :: vs)
                rest c'' env' st' ffi' ev' cs' h
          | cons e es' =>
              simp only [smallContinue, smallPush] at h
              cases h
              simp [smallContinue, smallPush]
      | cforce n =>
          cases hd : destThunk [v] st with
          | badRef => simp [smallContinue, hd] at h
          | notThunk =>
              cases hs : storeAssign n (.thunk .evaluated v) st with
              | none => simp [smallContinue, hd, hs] at h
              | some st2 =>
                  simp only [smallContinue, hd, hs, smallReturn] at h
                  cases h
                  simp [smallContinue, hd, hs, smallReturn]
          | isThunk mode val => simp [smallContinue, hd] at h
      | clog l _ e =>
          cases hl : doLog l v e with
          | none => simp [smallContinue, hl] at h
          | some res =>
              cases res with
              | exp e' =>
                  simp only [smallContinue, hl] at h
                  cases h
                  simp [smallContinue, hl]
              | val v' =>
                  simp only [smallContinue, hl, smallReturn] at h
                  cases h
                  simp [smallContinue, hl, smallReturn]
      | cif _ e1 e2 =>
          cases hi : doIf v e1 e2 with
          | none => simp [smallContinue, hi] at h
          | some e =>
              simp only [smallContinue, hi] at h
              cases h
              simp [smallContinue, hi]
      | cmatCheck _ pes errV =>
          by_cases hp : canPmatchAll env.c st (pes.map Prod.fst) v = true
          · simp only [smallContinue, hp, ite_true] at h
            cases h
            simp [smallContinue, hp]
          · simp [smallContinue, hp] at h
      | cmat _ pes errV =>
          cases pes with
          | nil =>
              simp only [smallContinue] at h
              cases h
              simp [smallContinue]
          | cons pe restPes =>
              rcases pe with ⟨p, e⟩
              by_cases hb : (patBindings p).Nodup
              · simp only [smallContinue, hb, ite_true] at h
                cases hp : pmatch env.c st p v [] with
                | typeError => simp [hp] at h
                | noMatch =>
                    simp only [hp] at h
                    cases h
                    simp [smallContinue, hb, hp]
                | «match» env'' =>
                    simp only [hp] at h
                    cases h
                    simp [smallContinue, hb, hp]
              · simp [smallContinue, hb] at h
      | clet n _ e =>
          simp only [smallContinue] at h
          cases h
          simp [smallContinue]
      | ccon n vs _ es =>
          cases es with
          | nil =>
              by_cases hc : doConCheck env.c n (vs.length + 1) = true
              · simp only [smallContinue, hc, ite_true] at h
                cases hb : buildConv env.c n (v :: vs) with
                | none => simp [hb] at h
                | some v' =>
                    simp only [hb, smallReturn] at h
                    cases h
                    simp [smallContinue, hc, hb, smallReturn]
              · simp [smallContinue, hc] at h
          | cons e es' =>
              by_cases hc : doConCheck env.c n
                  (vs.length + 1 + 1 + es'.length) = true
              · simp only [smallContinue, hc, ite_true, smallPush] at h
                cases h
                simp [smallContinue, hc, smallPush]
              · simp [smallContinue, hc] at h
      | ctannot _ _ =>
          simp only [smallContinue, smallReturn] at h
          cases h
          simp [smallContinue, smallReturn]
      | clannot _ _ =>
          simp only [smallContinue, smallReturn] at h
          cases h
          simp [smallContinue, smallReturn]

private theorem smallContinue_append_eabort {σ : Type}
    (st : Store Value) (ffi : HolFfiState σ) (v : Value)
    (c c'' : List SmallCtxt) (a : Abort)
    (h : smallContinue (st, ffi) v c = .eabort a) :
    smallContinue (st, ffi) v (c ++ c'') = .eabort a := by
  cases c with
  | nil => simp [smallContinue] at h
  | cons frame rest =>
      rcases frame with ⟨f, env⟩
      cases f with
      | craise _ => simp [smallContinue] at h
      | chandle _ _ => simp [smallContinue, smallReturn] at h
      | capp op vs _ es =>
          cases es with
          | nil =>
              simp only [smallContinue] at h
              exact smallApplication_append_eabort op env st ffi (v :: vs)
                rest c'' a h
          | cons e es' => simp [smallContinue, smallPush] at h
      | cforce n =>
          cases hd : destThunk [v] st with
          | badRef =>
              simp only [smallContinue, hd] at h
              cases h
              simp [smallContinue, hd]
          | notThunk =>
              cases hs : storeAssign n (.thunk .evaluated v) st with
              | none =>
                  simp only [smallContinue, hd, hs] at h
                  cases h
                  simp [smallContinue, hd, hs]
              | some st2 => simp [smallContinue, hd, hs, smallReturn] at h
          | isThunk mode val =>
              simp only [smallContinue, hd] at h
              cases h
              simp [smallContinue, hd]
      | clog l _ e =>
          cases hl : doLog l v e with
          | none =>
              simp only [smallContinue, hl] at h
              cases h
              simp [smallContinue, hl]
          | some res =>
              cases res with
              | exp e' => simp [smallContinue, hl] at h
              | val v' => simp [smallContinue, hl, smallReturn] at h
      | cif _ e1 e2 =>
          cases hi : doIf v e1 e2 with
          | none =>
              simp only [smallContinue, hi] at h
              cases h
              simp [smallContinue, hi]
          | some e => simp [smallContinue, hi] at h
      | cmatCheck _ pes errV =>
          by_cases hp : canPmatchAll env.c st (pes.map Prod.fst) v = true
          · simp [smallContinue, hp] at h
          · simp only [smallContinue, hp] at h
            cases h
            simp [smallContinue, hp]
      | cmat _ pes errV =>
          cases pes with
          | nil => simp [smallContinue] at h
          | cons pe restPes =>
              rcases pe with ⟨p, e⟩
              by_cases hb : (patBindings p).Nodup
              · simp only [smallContinue, hb, ite_true] at h
                cases hp : pmatch env.c st p v [] with
                | typeError =>
                    simp only [hp] at h
                    cases h
                    simp [smallContinue, hb, hp]
                | noMatch => simp [hp] at h
                | «match» env'' => simp [hp] at h
              · simp only [smallContinue, hb] at h
                cases h
                simp [smallContinue, hb]
      | clet n _ e => simp [smallContinue] at h
      | ccon n vs _ es =>
          cases es with
          | nil =>
              by_cases hc : doConCheck env.c n (vs.length + 1) = true
              · simp only [smallContinue, hc, ite_true] at h
                cases hb : buildConv env.c n (v :: vs) with
                | none =>
                    simp only [hb] at h
                    cases h
                    simp [smallContinue, hc, hb]
                | some v' => simp [hb, smallReturn] at h
              · simp only [smallContinue, hc] at h
                cases h
                simp [smallContinue, hc]
          | cons e es' =>
              by_cases hc : doConCheck env.c n
                  (vs.length + 1 + 1 + es'.length) = true
              · simp [smallContinue, hc, smallPush] at h
              · simp only [smallContinue, hc] at h
                cases h
                simp [smallContinue, hc]
      | ctannot _ _ => simp [smallContinue, smallReturn] at h
      | clannot _ _ => simp [smallContinue, smallReturn] at h

private theorem smallContinue_pair_append_estep {σ : Type}
    (s : Store Value × HolFfiState σ) (v : Value) (c c'' : List SmallCtxt)
    (env' : SemEnv Value) (s' : Store Value × HolFfiState σ) (ev' : ExpValExn)
    (cs' : List SmallCtxt)
    (h : smallContinue s v c = .estep (env', s', ev', cs')) :
    smallContinue s v (c ++ c'') = .estep (env', s', ev', cs' ++ c'') := by
  rcases s with ⟨st, ffi⟩
  rcases s' with ⟨st', ffi'⟩
  exact smallContinue_append_estep st ffi v c c'' env' st' ffi' ev' cs' h

private theorem smallContinue_pair_append_eabort {σ : Type}
    (s : Store Value × HolFfiState σ) (v : Value) (c c'' : List SmallCtxt)
    (a : Abort)
    (h : smallContinue s v c = .eabort a) :
    smallContinue s v (c ++ c'') = .eabort a := by
  rcases s with ⟨st, ffi⟩
  exact smallContinue_append_eabort st ffi v c c'' a h

private theorem smallApplication_pair_append_estep {σ : Type} (op : Op)
    (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (vs : List Value) (c c'' : List SmallCtxt) (env' : SemEnv Value)
    (s' : Store Value × HolFfiState σ) (ev' : ExpValExn)
    (cs' : List SmallCtxt)
    (h : smallApplication op env s vs c = .estep (env', s', ev', cs')) :
    smallApplication op env s vs (c ++ c'') =
      .estep (env', s', ev', cs' ++ c'') := by
  rcases s with ⟨st, ffi⟩
  rcases s' with ⟨st', ffi'⟩
  exact smallApplication_append_estep op env st ffi vs c c'' env' st' ffi'
    ev' cs' h

private theorem smallApplication_pair_append_eabort {σ : Type} (op : Op)
    (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (vs : List Value) (c c'' : List SmallCtxt) (a : Abort)
    (h : smallApplication op env s vs c = .eabort a) :
    smallApplication op env s vs (c ++ c'') = .eabort a := by
  rcases s with ⟨st, ffi⟩
  exact smallApplication_append_eabort op env st ffi vs c c'' a h

private theorem smallEStep_append_estep {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (ev : ExpValExn) (c c'' : List SmallCtxt)
    (env' : SemEnv Value) (s' : Store Value × HolFfiState σ) (ev' : ExpValExn)
    (cs' : List SmallCtxt)
    (h : smallEStep (env, s, ev, c) = .estep (env', s', ev', cs')) :
    smallEStep (env, s, ev, c ++ c'') = .estep (env', s', ev', cs' ++ c'') := by
  cases ev with
  | val v =>
      simp only [smallEStep] at h ⊢
      exact smallContinue_pair_append_estep s v c c'' env' s' ev' cs' h
  | exp e =>
      cases e with
      | lit l =>
          simp only [smallEStep, smallReturn] at h ⊢
          cases h
          rfl
      | raise e0 =>
          simp only [smallEStep, smallPush] at h ⊢
          cases h
          rfl
      | handle e0 pes =>
          simp only [smallEStep, smallPush] at h ⊢
          cases h
          rfl
      | con n es =>
          simp only [smallEStep] at h ⊢
          by_cases hc : doConCheck env.c n es.length = true
          · simp only [hc, ite_true] at h ⊢
            cases hrev : es.reverse with
            | nil =>
                simp only [hrev] at h ⊢
                cases hbc : buildConv env.c n [] with
                | none => simp [hbc] at h
                | some v =>
                    simp only [hbc, smallReturn] at h ⊢
                    cases h
                    rfl
            | cons e0 es' =>
                simp only [hrev, smallPush] at h ⊢
                cases h
                rfl
          · simp [hc] at h
      | var n =>
          simp only [smallEStep] at h ⊢
          cases hv : nsLookup env.v n with
          | none => simp [hv] at h
          | some v =>
              simp only [hv, smallReturn] at h ⊢
              cases h
              rfl
      | fn n e0 =>
          simp only [smallEStep, smallReturn] at h ⊢
          cases h
          rfl
      | app op es =>
          simp only [smallEStep] at h ⊢
          cases hrev : es.reverse with
          | nil =>
              simp only [hrev] at h ⊢
              exact smallApplication_pair_append_estep op env s [] c c'' env' s'
                ev' cs' h
          | cons e0 es' =>
              simp only [hrev, smallPush] at h ⊢
              cases h
              rfl
      | log l e1 e2 =>
          simp only [smallEStep, smallPush] at h ⊢
          cases h
          rfl
      | if_ e1 e2 e3 =>
          simp only [smallEStep, smallPush] at h ⊢
          cases h
          rfl
      | mat e0 pes =>
          simp only [smallEStep, smallPush] at h ⊢
          cases h
          rfl
      | let_ n e1 e2 =>
          simp only [smallEStep, smallPush] at h ⊢
          cases h
          rfl
      | letrec funs e0 =>
          simp only [smallEStep] at h ⊢
          by_cases hn : ¬ (funs.map Prod.fst).Nodup
          · simp only [ite_eq_left hn] at h
            cases h
          · simp only [ite_eq_right hn] at h ⊢
            cases h
            rfl
      | tannot e0 t =>
          simp only [smallEStep, smallPush] at h ⊢
          cases h
          rfl
      | lannot e0 l =>
          simp only [smallEStep, smallPush] at h ⊢
          cases h
          rfl
  | exn v =>
      cases c with
      | nil => simp [smallEStep] at h
      | cons frame rest =>
          rcases frame with ⟨f, env0⟩
          cases f with
          | chandle u pes =>
              cases u
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | craise u =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | capp op vs u es =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | cforce n =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | clog l u e =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | cif u e1 e2 =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | cmatCheck u pes ev =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | cmat u pes ev =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | clet n u e =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | ccon n vs u es =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | ctannot u t =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl
          | clannot u l =>
              simp only [smallEStep] at h ⊢
              cases h
              rfl

private theorem smallEStep_append_eabort {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (ev : ExpValExn) (c c'' : List SmallCtxt)
    (a : Abort)
    (h : smallEStep (env, s, ev, c) = .eabort a) :
    smallEStep (env, s, ev, c ++ c'') = .eabort a := by
  cases ev with
  | val v =>
      simp only [smallEStep] at h ⊢
      exact smallContinue_pair_append_eabort s v c c'' a h
  | exp e =>
      cases e with
      | lit l =>
          simp only [smallEStep, smallReturn] at h
          cases h
      | raise e0 =>
          simp only [smallEStep, smallPush] at h
          cases h
      | handle e0 pes =>
          simp only [smallEStep, smallPush] at h
          cases h
      | con n es =>
          simp only [smallEStep] at h ⊢
          by_cases hc : doConCheck env.c n es.length = true
          · simp only [ite_eq_left hc] at h ⊢
            cases hrev : es.reverse with
            | nil =>
                simp only [hrev] at h ⊢
                cases hbc : buildConv env.c n [] with
                | none =>
                    simp only [hbc] at h ⊢
                    exact h
                | some v =>
                    simp only [hbc, smallReturn] at h
                    cases h
            | cons e0 es' =>
                simp only [hrev, smallPush] at h
                cases h
          · simp only [ite_eq_right hc] at h ⊢
            exact h
      | var n =>
          simp only [smallEStep] at h ⊢
          cases hv : nsLookup env.v n with
          | none =>
              simp only [hv] at h ⊢
              exact h
          | some v =>
              simp only [hv, smallReturn] at h
              cases h
      | fn n e0 =>
          simp only [smallEStep, smallReturn] at h
          cases h
      | app op es =>
          simp only [smallEStep] at h ⊢
          cases hrev : es.reverse with
          | nil =>
              simp only [hrev] at h ⊢
              exact smallApplication_pair_append_eabort op env s [] c c'' a h
          | cons e0 es' =>
              simp only [hrev, smallPush] at h
              cases h
      | log l e1 e2 =>
          simp only [smallEStep, smallPush] at h
          cases h
      | if_ e1 e2 e3 =>
          simp only [smallEStep, smallPush] at h
          cases h
      | mat e0 pes =>
          simp only [smallEStep, smallPush] at h
          cases h
      | let_ n e1 e2 =>
          simp only [smallEStep, smallPush] at h
          cases h
      | letrec funs e0 =>
          simp only [smallEStep] at h ⊢
          by_cases hn : ¬ (funs.map Prod.fst).Nodup
          · simp only [ite_eq_left hn] at h ⊢
            exact h
          · simp [ite_eq_right hn] at h
      | tannot e0 t =>
          simp only [smallEStep, smallPush] at h
          cases h
      | lannot e0 l =>
          simp only [smallEStep, smallPush] at h
          cases h
  | exn v =>
      cases c with
      | nil => simp [smallEStep] at h
      | cons frame rest =>
          rcases frame with ⟨f, env0⟩
          cases f with
          | chandle u pes =>
              cases u
              simp only [smallEStep] at h
              cases h
          | craise u =>
              simp only [smallEStep] at h
              cases h
          | capp op vs u es =>
              simp only [smallEStep] at h
              cases h
          | cforce n =>
              simp only [smallEStep] at h
              cases h
          | clog l u e =>
              simp only [smallEStep] at h
              cases h
          | cif u e1 e2 =>
              simp only [smallEStep] at h
              cases h
          | cmatCheck u pes ev =>
              simp only [smallEStep] at h
              cases h
          | cmat u pes ev =>
              simp only [smallEStep] at h
              cases h
          | clet n u e =>
              simp only [smallEStep] at h
              cases h
          | ccon n vs u es =>
              simp only [smallEStep] at h
              cases h
          | ctannot u t =>
              simp only [smallEStep] at h
              cases h
          | clannot u l =>
              simp only [smallEStep] at h
              cases h

/-- HOL `application_thm` (`smallStepPropsScript.sml:31`), the alias of
    `smallStepScript.application_def`. HOL defines it by `fetch` with no proof
    of its own, so no proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "application_thm" 31]
theorem applicationThm {σ : Type} :
    ∀ (op : Op) (env : SemEnv Value) (s : Store Value × HolFfiState σ)
      (vs : List Value) (c : List SmallCtxt),
      smallApplication op env s vs c =
        match getOpClass op with
        | .funApp =>
            match doOpApp vs with
            | some (env', e) => .estep (env', s, .exp e, c)
            | none => .eabort .typeError
        | .force =>
            match vs with
            | [.loc b n] =>
                match destThunk [.loc b n] s.1 with
                | .badRef => .eabort .typeError
                | .notThunk => .eabort .typeError
                | .isThunk .evaluated v => .estep (env, s, .val v, c)
                | .isThunk .notEvaluated f =>
                    .estep (env, s, .val f,
                      ((.capp .opapp [.conv none []] () [], env) ::
                        ((.cforce n, env) :: c)))
            | _ => .eabort .typeError
        | _ =>
            match doApp s op vs with
            | none => .eabort .typeError
            | some (s', .val v) => smallReturn env s' v c
            | some (s', .err (.raise v)) => .estep (env, s', .exn v, c)
            | some (_s', .err (.abort a)) => .eabort a := by
  intro op env s vs c
  rfl

/-- HOL `list_end_case` (`smallStepPropsScript.sml:35`, source-local). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "list_end_case"]
theorem listEndCase {α : Type} : ∀ l : List α,
    l = [] ∨ ∃ (x : α) (l' : List α), l = l' ++ [x] := by
  intro l
  induction l with
  | nil => exact Or.inl rfl
  | cons a t ih =>
      rcases ih with hnil | ⟨x, l', ht⟩
      · subst hnil
        exact Or.inr ⟨a, [], rfl⟩
      · exact Or.inr ⟨x, a :: l', by simp [ht]⟩

/-- HOL `small_eval_prefix` (`smallStepPropsScript.sml:44-61`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_prefix" 44]
theorem smallEvalPrefix {α β : Type} :
    ∀ (s : Store Value × HolFfiState α) (env : SemEnv Value) (e : AstHOL.Exp)
      (c : List SmallCtxt) (_cenv' : β)
      (s' : Store Value × HolFfiState α) (env' : SemEnv Value)
      (e' : AstHOL.Exp) (c' : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      Relation.ReflTransGen smallEStepReln (env, s, .exp e, c)
          (env', s', .exp e', c') ∧
        smallEval env' s' e' c' r →
      smallEval env s e c r := by
  intro s env e c _cenv' s' env' e' c' r h
  obtain ⟨hrtc, hsmall⟩ := h
  rcases r with ⟨rstate, rres⟩
  cases rres with
  | val v =>
      simp only [smallEval] at hsmall ⊢
      rcases hsmall with ⟨env'', hr⟩
      exact ⟨env'', Relation.ReflTransGen.trans hrtc hr⟩
  | err err =>
      cases err with
      | raise v =>
          simp only [smallEval] at hsmall ⊢
          rcases hsmall with ⟨env'', hr⟩
          exact ⟨env'', Relation.ReflTransGen.trans hrtc hr⟩
      | abort a =>
          simp only [smallEval] at hsmall ⊢
          rcases hsmall with ⟨env'', e'', c'', hr, hstep⟩
          exact ⟨env'', e'', c'', Relation.ReflTransGen.trans hrtc hr, hstep⟩

/-- HOL `e_single_step_add_ctxt` (`smallStepPropsScript.sml:63`).
    Proof-length note: HOL's proof is 29 lines; this port is about 9.3x that
    with the private `smallEStep_append_estep` helper and its helpers counted,
    because every expression, value and exception step shape is split
    explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_single_step_add_ctxt" 63]
theorem eSingleStepAddCtxt {σ : Type} :
    ∀ (s : Store Value × HolFfiState σ) (env : SemEnv Value) (e : ExpValExn)
      (c : List SmallCtxt) (s' : Store Value × HolFfiState σ)
      (env' : SemEnv Value) (e' : ExpValExn) (c' c'' : List SmallCtxt),
      smallEStep (env, s, e, c) = .estep (env', s', e', c') →
      smallEStep (env, s, e, c ++ c'') = .estep (env', s', e', c' ++ c'') := by
  intro s env e c s' env' e' c' c'' h
  exact smallEStep_append_estep env s e c c'' env' s' e' c' h

/-- HOL `e_single_error_add_ctxt` (`smallStepPropsScript.sml:100`).
    Proof-length note: HOL's proof is 31 lines; this port is about 7.3x that
    with the private `smallEStep_append_eabort` helper and its helpers counted,
    because every expression, value and exception abort branch is split
    explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_single_error_add_ctxt" 100]
theorem eSingleErrorAddCtxt {α β : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α) (_fp : β)
      (e : ExpValExn) (c c' : List SmallCtxt) (a : Abort),
      smallEStep (env, s, e, c) = .eabort a →
      smallEStep (env, s, e, c ++ c') = .eabort a := by
  intro env s _fp e c c' a h
  exact smallEStep_append_eabort env s e c c' a h

/-- HOL `e_single_error_add_ctxt_optimise` (`smallStepPropsScript.sml:139`).
    Proof-length note: HOL's proof is 31 lines; this port is about 7.3x that
    with the private `smallEStep_append_eabort` helper and its helpers counted,
    because every expression, value and exception abort branch is split
    explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_single_error_add_ctxt_optimise" 139]
theorem eSingleErrorAddCtxtOptimise {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α) (e : ExpValExn)
      (c c' : List SmallCtxt) (a : Abort),
      smallEStep (env, s, e, c) = .eabort a →
      smallEStep (env, s, e, c ++ c') = .eabort a := by
  intro env s e c c' a h
  exact smallEStep_append_eabort env s e c c' a h

/-- HOL `e_step_add_ctxt_help` (`smallStepPropsScript.sml:179`, `[local]`).
    Proof-length note: HOL's proof is 9 lines, and this port is about 3x that,
    because Lean inducts on the closure with explicit endpoint tuple
    decomposition and transitivity steps. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_add_ctxt_help"]
theorem eStepAddCtxtHelp {σ : Type} :
    ∀ (st1 st2 : SmallStepState σ),
      Relation.ReflTransGen smallEStepReln st1 st2 →
      ∀ (s1 : Store Value × HolFfiState σ) (env1 : SemEnv Value)
        (e1 : ExpValExn) (c1 : List SmallCtxt)
        (s2 : Store Value × HolFfiState σ) (env2 : SemEnv Value)
        (e2 : ExpValExn) (c2 : List SmallCtxt) (c' : List SmallCtxt),
        st1 = (env1, s1, e1, c1) ∧ st2 = (env2, s2, e2, c2) →
        Relation.ReflTransGen smallEStepReln
          (env1, s1, e1, c1 ++ c') (env2, s2, e2, c2 ++ c') := by
  intro st1 st2 h
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl =>
      intro s1 env1 e1 c1 s2 env2 e2 c2 c' hEq
      rcases hEq with ⟨h1, h2⟩
      subst h1
      cases h2
      exact Relation.ReflTransGen.refl
  | single hstep =>
      intro s1 env1 e1 c1 s2 env2 e2 c2 c' hEq
      rcases hEq with ⟨h1, h2⟩
      subst h1
      subst h2
      exact Relation.ReflTransGen.single
        (eSingleStepAddCtxt s1 env1 e1 c1 s2 env2 e2 c2 c' hstep)
  | trans h1 h2 ih1 ih2 =>
      rename_i _a mid _c
      intro s1 env1 e1 c1 s3 env3 e3 c3 c' hEq
      rcases hEq with ⟨hstart, hend⟩
      subst hstart
      subst hend
      rcases mid with ⟨envb, sb, eb, cb⟩
      have hleft := ih1 s1 env1 e1 c1 sb envb eb cb c' ⟨rfl, rfl⟩
      have hright := ih2 sb envb eb cb s3 env3 e3 c3 c' ⟨rfl, rfl⟩
      exact Relation.ReflTransGen.trans hleft hright

/-- HOL `e_step_add_ctxt` (`smallStepPropsScript.sml:198`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_add_ctxt" 198]
theorem eStepAddCtxt {σ : Type} :
    ∀ (s1 : Store Value × HolFfiState σ) (env1 : SemEnv Value)
      (e1 : ExpValExn) (c1 : List SmallCtxt)
      (s2 : Store Value × HolFfiState σ) (env2 : SemEnv Value)
      (e2 : ExpValExn) (c2 : List SmallCtxt) (c' : List SmallCtxt),
      Relation.ReflTransGen smallEStepReln
        (env1, s1, e1, c1) (env2, s2, e2, c2) →
      Relation.ReflTransGen smallEStepReln
        (env1, s1, e1, c1 ++ c') (env2, s2, e2, c2 ++ c') := by
  intro s1 env1 e1 c1 s2 env2 e2 c2 c' h
  exact eStepAddCtxtHelp (env1, s1, e1, c1) (env2, s2, e2, c2) h
    s1 env1 e1 c1 s2 env2 e2 c2 c' ⟨rfl, rfl⟩

private theorem smallEStepReln_exn_cons {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (v : Value) (frame : SmallCtxt)
    (rest : List SmallCtxt)
    (hframe : ∀ (pes : List (Pat × AstHOL.Exp)) (env' : SemEnv Value),
      frame ≠ (.chandle () pes, env')) :
    smallEStepReln (env, s, .exn v, frame :: rest)
      (env, s, .exn v, rest) := by
  rcases frame with ⟨f, env0⟩
  cases f with
  | chandle u pes =>
      cases u
      exact absurd rfl (hframe pes env0)
  | craise u => simp [smallEStepReln, smallEStep]
  | capp op vs u es => simp [smallEStepReln, smallEStep]
  | cforce n => simp [smallEStepReln, smallEStep]
  | clog l u e => simp [smallEStepReln, smallEStep]
  | cif u e1 e2 => simp [smallEStepReln, smallEStep]
  | cmatCheck u pes ev => simp [smallEStepReln, smallEStep]
  | cmat u pes ev => simp [smallEStepReln, smallEStep]
  | clet n u e => simp [smallEStepReln, smallEStep]
  | ccon n vs u es => simp [smallEStepReln, smallEStep]
  | ctannot u t => simp [smallEStepReln, smallEStep]
  | clannot u l => simp [smallEStepReln, smallEStep]

/-- HOL `e_step_raise_lemma` (`smallStepPropsScript.sml:207`).
    Proof-length note: HOL's proof is 10 lines; this port is about 4.1x that
    with the private `smallEStepReln_exn_cons` helper counted (25 own lines),
    because Lean inducts on the continuation list and splits each frame
    constructor explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_raise_lemma" 207]
theorem eStepRaiseLemma {α β : Type} :
    ∀ (s : Store Value × HolFfiState α) (env : SemEnv Value) (_fp : β)
      (c : List SmallCtxt) (v : Value),
      (∀ x ∈ c, ¬ ∃ (pes : List (Pat × AstHOL.Exp)) (env' : SemEnv Value),
        x = (.chandle () pes, env')) ∧ c ≠ [] →
      Relation.ReflTransGen smallEStepReln (env, s, .exn v, c)
        (env, s, .exn v, []) := by
  intro s env _fp c v
  induction c with
  | nil =>
      intro h
      exact absurd rfl h.2
  | cons frame rest ih =>
      intro h
      obtain ⟨hall, _hne⟩ := h
      have hframe : ∀ (pes : List (Pat × AstHOL.Exp)) (env' : SemEnv Value),
          frame ≠ (.chandle () pes, env') := by
        intro pes env' heq
        exact hall frame (by simp) ⟨pes, env', heq⟩
      have hstep := smallEStepReln_exn_cons env s v frame rest hframe
      have htail : ∀ x ∈ rest,
          ¬ ∃ (pes : List (Pat × AstHOL.Exp)) (env' : SemEnv Value),
            x = (.chandle () pes, env') := by
        intro x hx
        exact hall x (List.mem_cons_of_mem _ hx)
      cases rest with
      | nil =>
          exact Relation.ReflTransGen.single hstep
      | cons r rs =>
          have ih' := ih ⟨htail, by simp⟩
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single hstep) ih'

/-- HOL `small_eval_err_add_ctxt` (`smallStepPropsScript.sml:226`, the
    original two-premise theorem before the `allow_rebind` rewrite).
    Proof-length note: HOL's proof is 20 lines, and this port is about 1x that. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_err_add_ctxt" 226]
theorem smallEvalErrAddCtxtOriginal {σ : Type} :
    ∀ (s : Store Value × HolFfiState σ) (env : SemEnv Value)
      (e : AstHOL.Exp) (c : List SmallCtxt) (err : ErrorResult Value)
      (c' : List SmallCtxt) (s' : Store Value × HolFfiState σ),
      (∀ x ∈ c', ¬ ∃ (pes : List (Pat × AstHOL.Exp)) (env' : SemEnv Value),
        x = (.chandle () pes, env')) →
      smallEval env s e c (s', .err err) →
      smallEval env s e (c ++ c') (s', .err err) := by
  intro s env e c err c' s' hevery hsmall
  cases err with
  | raise v =>
      simp only [smallEval] at hsmall ⊢
      rcases hsmall with ⟨env', hrtc⟩
      have hrtc' := eStepAddCtxt s env (.exp e) c s' env' (.exn v) [] c' hrtc
      cases c' with
      | nil =>
          exact ⟨env', by simpa using hrtc'⟩
      | cons frame rest =>
          have hraise := eStepRaiseLemma s' env' () (frame :: rest) v
            ⟨hevery, by simp⟩
          exact ⟨env', Relation.ReflTransGen.trans (by simpa using hrtc') hraise⟩
  | abort a =>
      simp only [smallEval] at hsmall ⊢
      rcases hsmall with ⟨env', e', cs, hrtc, hstep⟩
      have hrtc' := eStepAddCtxt s env (.exp e) c s' env' e' cs c' hrtc
      have hstep' := eSingleErrorAddCtxtOptimise env' s' e' cs c' a hstep
      exact ⟨env', e', cs ++ c', hrtc', hstep'⟩

/-- HOL `small_eval_err_add_ctxt` (`smallStepPropsScript.sml:254`, the
    `allow_rebind` theorem with the joined premise).
    Proof-length note: HOL line 254 is the `allow_rebind` conversion of the
    line 226 theorem and has no separate proof, so no proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_err_add_ctxt" 254]
theorem smallEvalErrAddCtxt {σ : Type} :
    ∀ (s : Store Value × HolFfiState σ) (env : SemEnv Value)
      (e : AstHOL.Exp) (c : List SmallCtxt) (err : ErrorResult Value)
      (c' : List SmallCtxt) (s' : Store Value × HolFfiState σ),
      (∀ x ∈ c', ∀ (pes : List (Pat × AstHOL.Exp)) (env' : SemEnv Value),
          x ≠ (.chandle () pes, env')) ∧
        smallEval env s e c (s', .err err) →
      smallEval env s e (c ++ c') (s', .err err) := by
  intro s env e c err c' s' h
  obtain ⟨hevery, hsmall⟩ := h
  exact smallEvalErrAddCtxtOriginal s env e c err c' s'
    (fun x hx ⟨pes, env', heq⟩ => hevery x hx pes env' heq) hsmall

private theorem rtc_smallEStepReln_step_iff_of_ne {σ : Type}
    {a b t : SmallStepState σ} (h : smallEStepReln a b) (hne : a ≠ t) :
    Relation.ReflTransGen smallEStepReln a t ↔
      Relation.ReflTransGen smallEStepReln b t := by
  constructor
  · intro hrtc
    rcases (Relation.ReflTransGen.cases_head_iff).mp hrtc with
      hEq | ⟨c, hstep, hrest⟩
    · exact absurd hEq hne
    · unfold smallEStepReln at h hstep
      rw [h] at hstep
      cases hstep
      exact hrest
  · intro hrtc
    exact Relation.ReflTransGen.head h hrtc

private theorem smallEval_exp_step {σ : Type}
    (env : SemEnv Value) (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (c : List SmallCtxt) (env' : SemEnv Value)
    (s' : Store Value × HolFfiState σ) (e' : AstHOL.Exp)
    (c' : List SmallCtxt)
    (h : smallEStep (env, s, .exp e, c) = .estep (env', s', .exp e', c'))
    (r : (Store Value × HolFfiState σ) × Result Value Value) :
    smallEval env s e c r ↔ smallEval env' s' e' c' r := by
  have hstep : smallEStepReln (env, s, .exp e, c)
      (env', s', .exp e', c') := h
  rcases r with ⟨sr, res⟩
  cases res with
  | val v =>
      simp only [smallEval]
      constructor
      · rintro ⟨env2, hrtc⟩
        have hne : ((env, s, ExpValExn.exp e, c) : SmallStepState σ) ≠
            ((env2, sr, ExpValExn.val v, []) : SmallStepState σ) := by
          intro heq
          cases heq
        exact ⟨env2, (rtc_smallEStepReln_step_iff_of_ne hstep hne).mp hrtc⟩
      · rintro ⟨env2, hrtc⟩
        have hne : ((env, s, ExpValExn.exp e, c) : SmallStepState σ) ≠
            ((env2, sr, ExpValExn.val v, []) : SmallStepState σ) := by
          intro heq
          cases heq
        exact ⟨env2, (rtc_smallEStepReln_step_iff_of_ne hstep hne).mpr hrtc⟩
  | err err =>
      cases err with
      | raise v =>
          simp only [smallEval]
          constructor
          · rintro ⟨env2, hrtc⟩
            have hne : ((env, s, ExpValExn.exp e, c) : SmallStepState σ) ≠
                ((env2, sr, ExpValExn.exn v, []) : SmallStepState σ) := by
              intro heq
              cases heq
            exact ⟨env2, (rtc_smallEStepReln_step_iff_of_ne hstep hne).mp hrtc⟩
          · rintro ⟨env2, hrtc⟩
            have hne : ((env, s, ExpValExn.exp e, c) : SmallStepState σ) ≠
                ((env2, sr, ExpValExn.exn v, []) : SmallStepState σ) := by
              intro heq
              cases heq
            exact ⟨env2, (rtc_smallEStepReln_step_iff_of_ne hstep hne).mpr hrtc⟩
      | abort a0 =>
          simp only [smallEval]
          constructor
          · rintro ⟨env2, e2, c2, hrtc, habort⟩
            have hne : ((env, s, ExpValExn.exp e, c) : SmallStepState σ) ≠
                ((env2, sr, e2, c2) : SmallStepState σ) := by
              intro heq
              cases heq
              rw [h] at habort
              cases habort
            exact ⟨env2, e2, c2,
              (rtc_smallEStepReln_step_iff_of_ne hstep hne).mp hrtc, habort⟩
          · rintro ⟨env2, e2, c2, hrtc, habort⟩
            have hne : ((env, s, ExpValExn.exp e, c) : SmallStepState σ) ≠
                ((env2, sr, e2, c2) : SmallStepState σ) := by
              intro heq
              cases heq
              rw [h] at habort
              cases habort
            exact ⟨env2, e2, c2,
              (rtc_smallEStepReln_step_iff_of_ne hstep hne).mpr hrtc, habort⟩

/-- HOL `small_eval_raise` (`smallStepPropsScript.sml:308`).
    Proof-length note: HOL's proof is 1 line; this port is about 71x that with
    the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_raise" 308]
theorem smallEvalRaise {α β γ : Type} :
    ∀ (s : Store Value × HolFfiState α) (env : SemEnv Value) (_cn : β)
      (e1 : AstHOL.Exp) (_pes : γ) (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      smallEval env s (.raise e1) c r ↔
        smallEval env s e1 ((.craise (), env) :: c) r := by
  intro s env _cn e1 _pes c r
  exact smallEval_exp_step env s (.raise e1) c env s e1 ((.craise (), env) :: c)
    (by simp [smallEStep, smallPush]) r

/-- HOL `small_eval_handle` (`smallStepPropsScript.sml:316`).
    Proof-length note: HOL's proof is 1 line; this port is about 71x that with
    the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_handle" 316]
theorem smallEvalHandle {α β : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α) (_cn : β)
      (e1 : AstHOL.Exp) (pes : List (Pat × AstHOL.Exp))
      (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      smallEval env s (.handle e1 pes) c r ↔
        smallEval env s e1 ((.chandle () pes, env) :: c) r := by
  intro env s _cn e1 pes c r
  exact smallEval_exp_step env s (.handle e1 pes) c env s e1
    ((.chandle () pes, env) :: c) (by simp [smallEStep, smallPush]) r

/-- HOL `small_eval_con` (`smallStepPropsScript.sml:324`).
    Proof-length note: HOL's proof is 4 lines; this port is about 18.5x that
    with the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_con" 324]
theorem smallEvalCon {α β : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (cn : Option (Ident ModN ConN)) (e1 : AstHOL.Exp)
      (es : List AstHOL.Exp) (_ns : β) (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      doConCheck env.c cn (es ++ [e1]).length = true →
      (smallEval env s (.con cn (es ++ [e1])) c r ↔
        smallEval env s e1 ((.ccon cn [] () es.reverse, env) :: c) r) := by
  intro env s cn e1 es _ns c r hcheck
  have hcheck' : doConCheck env.c cn (es.length + 1) = true := by
    simpa using hcheck
  exact smallEval_exp_step env s (.con cn (es ++ [e1])) c env s e1
    ((.ccon cn [] () es.reverse, env) :: c)
    (by simp [smallEStep, smallPush, hcheck']) r

/-- HOL `small_eval_app` (`smallStepPropsScript.sml:337`).
    Proof-length note: HOL's proof is 14 lines; this port is about 6.7x that
    with the private `smallEval_exp_step` and list-end helpers counted,
    because the argument-list split and one-step cases are all explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_app" 337]
theorem smallEvalApp {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α) (op : Op)
      (es : List AstHOL.Exp) (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      smallEval env s (.app op es) c r ↔
        es = [] ∧ smallEval env s (.app op []) c r ∨
          ∃ (e : AstHOL.Exp) (es' : List AstHOL.Exp),
            es = es' ++ [e] ∧
              smallEval env s e ((.capp op [] () es'.reverse, env) :: c) r := by
  intro env s op es c r
  rcases listEndCase es with hnil | ⟨e, es', heq⟩
  · subst hnil
    constructor
    · intro h
      exact Or.inl ⟨rfl, h⟩
    · intro h
      rcases h with ⟨_, h⟩ | ⟨e0, es0, hnil, _⟩
      · exact h
      · simp at hnil
  · subst heq
    have hstep := smallEval_exp_step env s (.app op (es' ++ [e])) c env s e
      ((.capp op [] () es'.reverse, env) :: c)
      (by simp [smallEStep, smallPush]) r
    rw [hstep]
    constructor
    · intro h
      exact Or.inr ⟨e, es', rfl, h⟩
    · intro h
      rcases h with ⟨hnil, _⟩ | ⟨e0, es0, heq, h⟩
      · simp at hnil
      · have hinj := List.append_singleton_inj.mp heq
        rcases hinj with ⟨hes, he⟩
        subst hes
        subst he
        exact h

/-- HOL `small_eval_log` (`smallStepPropsScript.sml:359`).
    Proof-length note: HOL's proof is 1 line; this port is about 71x that with
    the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_log" 359]
theorem smallEvalLog {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α) (op : Lop)
      (e1 e2 : AstHOL.Exp) (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      smallEval env s (.log op e1 e2) c r ↔
        smallEval env s e1 ((.clog op () e2, env) :: c) r := by
  intro env s op e1 e2 c r
  exact smallEval_exp_step env s (.log op e1 e2) c env s e1
    ((.clog op () e2, env) :: c) (by simp [smallEStep, smallPush]) r

/-- HOL `small_eval_if` (`smallStepPropsScript.sml:367`).
    Proof-length note: HOL's proof is 1 line; this port is about 71x that with
    the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_if" 367]
theorem smallEvalIf {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (e1 e2 e3 : AstHOL.Exp) (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      smallEval env s (.if_ e1 e2 e3) c r ↔
        smallEval env s e1 ((.cif () e2 e3, env) :: c) r := by
  intro env s e1 e2 e3 c r
  exact smallEval_exp_step env s (.if_ e1 e2 e3) c env s e1
    ((.cif () e2 e3, env) :: c) (by simp [smallEStep, smallPush]) r

/-- HOL `small_eval_match` (`smallStepPropsScript.sml:375`).
    Proof-length note: HOL's proof is 1 line; this port is about 72x that with
    the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_match" 375]
theorem smallEvalMatch {α β : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (e1 : AstHOL.Exp) (pes : List (Pat × AstHOL.Exp))
      (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value) (_err_v : β),
      smallEval env s (.mat e1 pes) c r ↔
        smallEval env s e1 ((.cmatCheck () pes bindExnV, env) :: c) r := by
  intro env s e1 pes c r _err_v
  exact smallEval_exp_step env s (.mat e1 pes) c env s e1
    ((.cmatCheck () pes bindExnV, env) :: c)
    (by simp [smallEStep, smallPush]) r

/-- HOL `small_eval_let` (`smallStepPropsScript.sml:383`).
    Proof-length note: HOL's proof is 1 line; this port is about 71x that with
    the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_let" 383]
theorem smallEvalLet {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (n : Option VarN) (e1 e2 : AstHOL.Exp) (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      smallEval env s (.let_ n e1 e2) c r ↔
        smallEval env s e1 ((.clet n () e2, env) :: c) r := by
  intro env s n e1 e2 c r
  exact smallEval_exp_step env s (.let_ n e1 e2) c env s e1
    ((.clet n () e2, env) :: c) (by simp [smallEStep, smallPush]) r

/-- HOL `small_eval_letrec` (`smallStepPropsScript.sml:391`).
    Proof-length note: HOL's proof is 1 line; this port is about 72x that with
    the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_letrec" 391]
theorem smallEvalLetrec {α β γ : Type} :
    ∀ (_menv : α) (_cenv : β) (env : SemEnv Value)
      (s : Store Value × HolFfiState γ)
      (funs : List (VarN × VarN × AstHOL.Exp)) (e1 : AstHOL.Exp)
      (c : List SmallCtxt)
      (r : (Store Value × HolFfiState γ) × Result Value Value),
      (funs.map Prod.fst).Nodup →
      (smallEval env s (.letrec funs e1) c r ↔
        smallEval { env with v := buildRecEnv funs env env.v } s e1 c r) := by
  intro _menv _cenv env s funs e1 c r hnodup
  exact smallEval_exp_step env s (.letrec funs e1) c
    { env with v := buildRecEnv funs env env.v } s e1 c
    (by simp [smallEStep, hnodup]) r

/-- HOL `small_eval_tannot` (`smallStepPropsScript.sml:400`).
    Proof-length note: HOL's proof is 1 line; this port is about 71x that with
    the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_tannot" 400]
theorem smallEvalTannot {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (e1 : AstHOL.Exp) (t : AstT) (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      smallEval env s (.tannot e1 t) c r ↔
        smallEval env s e1 ((.ctannot () t, env) :: c) r := by
  intro env s e1 t c r
  exact smallEval_exp_step env s (.tannot e1 t) c env s e1
    ((.ctannot () t, env) :: c) (by simp [smallEStep, smallPush]) r

/-- HOL `small_eval_lannot` (`smallStepPropsScript.sml:408`).
    Proof-length note: HOL's proof is 1 line; this port is about 71x that with
    the private `smallEval_exp_step` helper counted, because the generic
    one-step expression equivalence spells out all constructor and side cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_lannot" 408]
theorem smallEvalLannot {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (e1 : AstHOL.Exp) (l : Locs) (c : List SmallCtxt)
      (r : (Store Value × HolFfiState α) × Result Value Value),
      smallEval env s (.lannot e1 l) c r ↔
        smallEval env s e1 ((.clannot () l, env) :: c) r := by
  intro env s e1 l c r
  exact smallEval_exp_step env s (.lannot e1 l) c env s e1
    ((.clannot () l, env) :: c) (by simp [smallEStep, smallPush]) r

/-- HOL `Inductive small_eval_list`
    (`smallStepPropsScript.sml:416-436`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_list" 416]
inductive SmallEvalList {σ : Type} :
    SemEnv Value → (Store Value × HolFfiState σ) → List AstHOL.Exp →
      (Store Value × HolFfiState σ) × Result (List Value) Value → Prop where
  | nil (env : SemEnv Value) (s : Store Value × HolFfiState σ) :
      SmallEvalList env s [] (s, .val [])
  | consVal {s1 : Store Value × HolFfiState σ} {env : SemEnv Value}
      {e : AstHOL.Exp} {es : List AstHOL.Exp} {v : Value}
      {vs : List Value} {s2 s3 : Store Value × HolFfiState σ}
      {env' : SemEnv Value}
      (hstep : Relation.ReflTransGen smallEStepReln
        (env, s1, .exp e, []) (env', s2, .val v, []))
      (hlist : SmallEvalList env s2 es (s3, .val vs)) :
      SmallEvalList env s1 (e :: es) (s3, .val (v :: vs))
  | consRaiseExn {s1 : Store Value × HolFfiState σ} {env : SemEnv Value}
      {e : AstHOL.Exp} {es : List AstHOL.Exp} {env' : SemEnv Value}
      {s3 : Store Value × HolFfiState σ} {err_v : Value}
      (hstep : Relation.ReflTransGen smallEStepReln
        (env, s1, .exp e, []) (env', s3, .exn err_v, [])) :
      SmallEvalList env s1 (e :: es) (s3, .err (.raise err_v))
  | consRaiseTail {s1 : Store Value × HolFfiState σ} {env : SemEnv Value}
      {e : AstHOL.Exp} {es : List AstHOL.Exp} {env' : SemEnv Value}
      {s2 s3 : Store Value × HolFfiState σ} {v err_v : Value}
      (hstep : Relation.ReflTransGen smallEStepReln
        (env, s1, .exp e, []) (env', s2, .val v, []))
      (hlist : SmallEvalList env s2 es (s3, .err (.raise err_v))) :
      SmallEvalList env s1 (e :: es) (s3, .err (.raise err_v))
  | consAbortStep {a : Abort} {s1 : Store Value × HolFfiState σ}
      {env : SemEnv Value} {e : AstHOL.Exp} {es : List AstHOL.Exp}
      {e' : ExpValExn} {c' : List SmallCtxt} {env' : SemEnv Value}
      {s3 : Store Value × HolFfiState σ}
      (hstep : Relation.ReflTransGen smallEStepReln
        (env, s1, .exp e, []) (env', s3, e', c'))
      (habort : smallEStep (env', s3, e', c') = .eabort a) :
      SmallEvalList env s1 (e :: es) (s3, .err (.abort a))
  | consAbortTail {a : Abort} {s1 : Store Value × HolFfiState σ}
      {env : SemEnv Value} {e : AstHOL.Exp} {es : List AstHOL.Exp}
      {env' : SemEnv Value} {s2 : Store Value × HolFfiState σ}
      {v : Value} {s3 : Store Value × HolFfiState σ}
      (hstep : Relation.ReflTransGen smallEStepReln
        (env, s1, .exp e, []) (env', s2, .val v, []))
      (hlist : SmallEvalList env s2 es (s3, .err (.abort a))) :
      SmallEvalList env s1 (e :: es) (s3, .err (.abort a))

/-- HOL `small_eval_list_length` (`smallStepPropsScript.sml:438`).
    Proof-length note: HOL's proof is 3 lines, and this port is about 8x that,
    because Lean inducts explicitly on `SmallEvalList` and handles each
    constructor's value/error list shape. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_list_length" 438]
theorem smallEvalListLength {σ : Type} :
    ∀ (env : SemEnv Value) (s1 : Store Value × HolFfiState σ)
      (es : List AstHOL.Exp)
      (r : (Store Value × HolFfiState σ) × Result (List Value) Value),
      SmallEvalList env s1 es r →
      ∀ (vs : List Value) (s2 : Store Value × HolFfiState σ),
        r = (s2, .val vs) → es.length = vs.length := by
  intro env s1 es r h
  induction h with
  | nil env s =>
      intro vs s2 heq
      cases heq
      rfl
  | consVal hstep hlist ih =>
      intro vs s2 heq
      cases heq
      simp only [List.length_cons]
      rw [ih _ _ rfl]
  | consRaiseExn hstep =>
      intro vs s2 heq
      cases heq
  | consRaiseTail hstep hlist ih =>
      intro vs s2 heq
      cases heq
  | consAbortStep hstep habort =>
      intro vs s2 heq
      cases heq
  | consAbortTail hstep hlist ih =>
      intro vs s2 heq
      cases heq

private theorem smallEStep_val_ccon_nil {σ : Type} (env env' : SemEnv Value)
    (s : Store Value × HolFfiState σ) (v : Value)
    (cn : Option (Ident ModN ConN)) (vs' : List Value) (v_con : Value)
    (hcheck : doConCheck env.c cn (vs'.length + 1) = true)
    (hconv : buildConv env.c cn (v :: vs') = some v_con) :
    smallEStep (env', s, .val v, [(.ccon cn vs' () [], env)]) =
      .estep (env, s, .val v_con, []) := by
  simp [smallEStep, smallContinue, hcheck, hconv, smallReturn]

private theorem smallEStep_val_ccon_cons {σ : Type} (env env' : SemEnv Value)
    (s : Store Value × HolFfiState σ) (v : Value)
    (cn : Option (Ident ModN ConN)) (vs' : List Value)
    (e : AstHOL.Exp) (es : List AstHOL.Exp)
    (hcheck : doConCheck env.c cn (vs'.length + 1 + 1 + es.length) = true) :
    smallEStep (env', s, .val v, [(.ccon cn vs' () (e :: es), env)]) =
      .estep (env, s, .exp e, [(.ccon cn (v :: vs') () es, env)]) := by
  simp [smallEStep, smallContinue, hcheck, smallPush]

/-- HOL `small_eval_list_step` (`smallStepPropsScript.sml:447`).
    Proof-length note: HOL's proof is 32 lines, and this port is about 2.3x that,
    because Lean writes out the list-evaluation clause cases and the
    constructor-context step lemmas that HOL's `every_case_tac` discharges. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_list_step" 447]
theorem smallEvalListStep {α : Type} :
    ∀ (env : SemEnv Value) (s2 : Store Value × HolFfiState α)
      (es : List AstHOL.Exp)
      (r : (Store Value × HolFfiState α) × Result (List Value) Value),
      SmallEvalList env s2 es r →
      ∀ (e : AstHOL.Exp) (v : Value) (vs : List Value)
        (cn : Option (Ident ModN ConN)) (vs' : List Value)
        (env' : SemEnv Value) (s1 : Store Value × HolFfiState α)
        (s3 : Store Value × HolFfiState α) (v_con : Value),
        doConCheck env.c cn (vs'.length + 1 + vs.length) = true ∧
        buildConv env.c cn ((vs'.reverse ++ [v] ++ vs).reverse) = some v_con ∧
        r = (s3, .val vs) ∧
        Relation.ReflTransGen smallEStepReln
          (env, s1, .exp e, []) (env', s2, .val v, []) →
        Relation.ReflTransGen smallEStepReln
          (env, s1, .exp e, [(.ccon cn vs' () es, env)])
          (env, s3, .val v_con, []) := by
  intro env s2 es r h
  induction h with
  | nil env0 s0 =>
      intro e v vs cn vs' env' s1 s3 v_con hprem
      obtain ⟨hcheck, hconv, hr, hstepExt⟩ := hprem
      cases hr
      simp only [List.length_nil, Nat.add_zero] at hcheck
      have hconv' : buildConv env0.c cn (v :: vs') = some v_con := by
        have hinner : (vs'.reverse ++ [v]).reverse = v :: vs' := by
          simp
        rw [← hinner]
        simpa using hconv
      let frame : SmallCtxt := (.ccon cn vs' () [], env0)
      have hctx := eStepAddCtxt s1 env0 (.exp e) [] s0 env' (.val v) []
        [frame] hstepExt
      have hstep1 := smallEStep_val_ccon_nil env0 env' s0 v cn vs' v_con
        hcheck hconv'
      have hstepRel : smallEStepReln (env', s0, .val v, [frame])
          (env0, s0, .val v_con, []) := hstep1
      have hleft := Relation.ReflTransGen.tail hctx hstepRel
      exact hleft
  | @consVal s1c envc ec esc vc vsc s2c s3c env'c hhead hlist ih =>
      intro e v vs cn vs' env' s1 s3 v_con hprem
      obtain ⟨hcheck, hconv, hr, hstepExt⟩ := hprem
      cases hr
      have hlen : esc.length = vsc.length :=
        smallEvalListLength envc s2c esc (s3c, .val vsc) hlist vsc s3c rfl
      have hcheckStep : doConCheck envc.c cn (vs'.length + 1 + 1 + esc.length) = true := by
        have heq : vs'.length + 1 + 1 + esc.length =
            vs'.length + 1 + (vc :: vsc).length := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hcheck
      have hcheckTail : doConCheck envc.c cn
          ((v :: vs').length + 1 + vsc.length) = true := by
        have heq : (v :: vs').length + 1 + vsc.length =
            vs'.length + 1 + (vc :: vsc).length := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hcheck
      have hconvTail : buildConv envc.c cn
          (((v :: vs').reverse ++ [vc] ++ vsc).reverse) = some v_con := by
        have hinner : (v :: vs').reverse ++ [vc] ++ vsc =
            vs'.reverse ++ [v] ++ (vc :: vsc) := by
          simp [List.append_assoc]
        rw [hinner]
        exact hconv
      let frame : SmallCtxt := (.ccon cn vs' () (ec :: esc), envc)
      have hctx := eStepAddCtxt s1 envc (.exp e) [] s1c env' (.val v) []
        [frame] hstepExt
      have hstep1Rel : smallEStepReln (env', s1c, .val v, [frame])
          (envc, s1c, .exp ec, [(.ccon cn (v :: vs') () esc, envc)]) :=
        smallEStep_val_ccon_cons envc env' s1c v cn vs' ec esc hcheckStep
      have hleft := Relation.ReflTransGen.tail hctx hstep1Rel
      have htail := ih ec vc vsc cn (v :: vs') env'c s1c s3c v_con
        ⟨hcheckTail, hconvTail, rfl, hhead⟩
      exact Relation.ReflTransGen.trans hleft htail
  | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstepHead =>
      intro e v vs cn vs' env' s1 s3 v_con hprem
      obtain ⟨hcheck, hconv, hr, hstepExt⟩ := hprem
      cases hr
  | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc hstepHead hlist ih =>
      intro e v vs cn vs' env' s1 s3 v_con hprem
      obtain ⟨hcheck, hconv, hr, hstepExt⟩ := hprem
      cases hr
  | @consAbortStep a s1c envc ec esc e' c' env'c s3c hstepHead habortHead =>
      intro e v vs cn vs' env' s1 s3 v_con hprem
      obtain ⟨hcheck, hconv, hr, hstepExt⟩ := hprem
      cases hr
  | @consAbortTail a s1c envc ec esc env'c s2c vc s3c hstepHead hlist ih =>
      intro e v vs cn vs' env' s1 s3 v_con hprem
      obtain ⟨hcheck, hconv, hr, hstepExt⟩ := hprem
      cases hr

/-- HOL `small_eval_list_err` (`smallStepPropsScript.sml:491`).
    Proof-length note: HOL's proof is 28 lines, and this port is about 3x that,
    because Lean writes out the list-evaluation clauses, constructor-context
    cases, and helper step equations used by the induction. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_list_err" 491]
theorem smallEvalListErr {α : Type} :
    ∀ (env : SemEnv Value) (s2 : Store Value × HolFfiState α)
      (es : List AstHOL.Exp)
      (r : (Store Value × HolFfiState α) × Result (List Value) Value),
      SmallEvalList env s2 es r →
      ∀ (e : ExpValExn) (v : Value) (err_v : Value)
        (cn : Option (Ident ModN ConN)) (vs' : List Value)
        (env' : SemEnv Value) (s1 : Store Value × HolFfiState α)
        (s3 : Store Value × HolFfiState α),
        doConCheck env.c cn (vs'.length + 1 + es.length) = true ∧
        r = (s3, .err (.raise err_v)) ∧
        Relation.ReflTransGen smallEStepReln (env, s1, e, [])
          (env', s2, .val v, []) →
        ∃ env'', Relation.ReflTransGen smallEStepReln
          (env, s1, e, [(.ccon cn vs' () es, env)])
          (env'', s3, .exn err_v, []) := by
  intro env s2 es r h
  induction h with
  | nil env0 s0 =>
      intro e v err_v cn vs' env' s1 s3 hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
  | @consVal s1c envc ec esc vc vsc s2c s3c env'c hhead hlist ih =>
      intro e v err_v cn vs' env' s1 s3 hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
  | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstepHead =>
      intro e v err_v cn vs' env' s1 s3 hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
      have hcheckStep : doConCheck envc.c cn
          (vs'.length + 1 + 1 + esc.length) = true := by
        have heq : vs'.length + 1 + 1 + esc.length =
            vs'.length + 1 + (ec :: esc).length := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hcheck
      let frame : SmallCtxt := (.ccon cn vs' () (ec :: esc), envc)
      have hctx := eStepAddCtxt s1 envc e [] s1c env' (.val v) [] [frame]
        hstepExt
      have hstepRel : smallEStepReln (env', s1c, .val v, [frame])
          (envc, s1c, .exp ec, [(.ccon cn (v :: vs') () esc, envc)]) :=
        smallEStep_val_ccon_cons envc env' s1c v cn vs' ec esc hcheckStep
      have hleft := Relation.ReflTransGen.tail hctx hstepRel
      let newframe : SmallCtxt := (.ccon cn (v :: vs') () esc, envc)
      have hmid := eStepAddCtxt s1c envc (.exp ec) [] s3c env'c (.exn err_vc)
        [] [newframe] hstepHead
      have htoMid := Relation.ReflTransGen.trans hleft hmid
      have hnot : ∀ x ∈ [newframe], ¬ ∃ (pes : List (Pat × AstHOL.Exp))
          (env'' : SemEnv Value), x = (.chandle () pes, env'') := by
        intro x hx hex
        simp only [List.mem_singleton] at hx
        subst hx
        rcases hex with ⟨pes, env'', heq⟩
        have hnc : newframe = (.ccon cn (v :: vs') () esc, envc) := rfl
        rw [hnc] at heq
        cases heq
      have hraise := eStepRaiseLemma s3c env'c () [newframe] err_vc
        ⟨hnot, by simp⟩
      exact ⟨env'c, Relation.ReflTransGen.trans htoMid hraise⟩
  | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc hstepHead hlist ih =>
      intro e v err_v cn vs' env' s1 s3 hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
      have hcheckStep : doConCheck envc.c cn
          (vs'.length + 1 + 1 + esc.length) = true := by
        have heq : vs'.length + 1 + 1 + esc.length =
            vs'.length + 1 + (ec :: esc).length := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hcheck
      have hcheckTail : doConCheck envc.c cn
          ((v :: vs').length + 1 + esc.length) = true := by
        have heq : (v :: vs').length + 1 + esc.length =
            vs'.length + 1 + (ec :: esc).length := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hcheck
      let frame : SmallCtxt := (.ccon cn vs' () (ec :: esc), envc)
      have hctx := eStepAddCtxt s1 envc e [] s1c env' (.val v) [] [frame]
        hstepExt
      have hstepRel : smallEStepReln (env', s1c, .val v, [frame])
          (envc, s1c, .exp ec, [(.ccon cn (v :: vs') () esc, envc)]) :=
        smallEStep_val_ccon_cons envc env' s1c v cn vs' ec esc hcheckStep
      have hleft := Relation.ReflTransGen.tail hctx hstepRel
      have htail := ih (.exp ec) vc err_vc cn (v :: vs') env'c s1c s3c
        ⟨hcheckTail, rfl, hstepHead⟩
      rcases htail with ⟨env'', htailRTC⟩
      exact ⟨env'', Relation.ReflTransGen.trans hleft htailRTC⟩
  | @consAbortStep a s1c envc ec esc e' c' env'c s3c hstepHead habortHead =>
      intro e v err_v cn vs' env' s1 s3 hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
  | @consAbortTail a s1c envc ec esc env'c s2c vc s3c hstepHead hlist ih =>
      intro e v err_v cn vs' env' s1 s3 hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr

/-- HOL `small_eval_list_terr` (`smallStepPropsScript.sml:530`).
    Proof-length note: HOL's proof is 25 lines, and this port is about 3x that,
    because Lean writes out the list-evaluation clauses, type-error cases,
    and continuation step lemmas explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_list_terr" 530]
theorem smallEvalListTerr {α β : Type} :
    ∀ (env : SemEnv Value) (s2 : Store Value × HolFfiState α)
      (es : List AstHOL.Exp)
      (r : (Store Value × HolFfiState α) × Result (List Value) Value),
      SmallEvalList env s2 es r →
      ∀ (e : ExpValExn) (v : Value) (_err : β)
        (cn : Option (Ident ModN ConN)) (vs' : List Value)
        (env' : SemEnv Value) (s1 : Store Value × HolFfiState α)
        (s3 : Store Value × HolFfiState α) (a : Abort),
        doConCheck env.c cn (vs'.length + 1 + es.length) = true ∧
        r = (s3, .err (.abort a)) ∧
        Relation.ReflTransGen smallEStepReln (env, s1, e, [])
          (env', s2, .val v, []) →
        ∃ env'' e' c', Relation.ReflTransGen smallEStepReln
          (env, s1, e, [(.ccon cn vs' () es, env)]) (env'', s3, e', c') ∧
          smallEStep (env'', s3, e', c') = .eabort a := by
  intro env s2 es r h
  induction h with
  | nil env0 s0 =>
      intro e v err cn vs' env' s1 s3 a hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
  | @consVal s1c envc ec esc vc vsc s2c s3c env'c hhead hlist ih =>
      intro e v err cn vs' env' s1 s3 a hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
  | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstepHead =>
      intro e v err cn vs' env' s1 s3 a hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
  | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc hstepHead hlist ih =>
      intro e v err cn vs' env' s1 s3 a hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
  | @consAbortStep ac s1c envc ec esc e' c' env'c s3c hstepHead habortHead =>
      intro e v err cn vs' env' s1 s3 a hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
      have hcheckStep : doConCheck envc.c cn
          (vs'.length + 1 + 1 + esc.length) = true := by
        have heq : vs'.length + 1 + 1 + esc.length =
            vs'.length + 1 + (ec :: esc).length := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hcheck
      let frame : SmallCtxt := (.ccon cn vs' () (ec :: esc), envc)
      have hctx := eStepAddCtxt s1 envc e [] s1c env' (.val v) [] [frame]
        hstepExt
      have hstepRel : smallEStepReln (env', s1c, .val v, [frame])
          (envc, s1c, .exp ec, [(.ccon cn (v :: vs') () esc, envc)]) :=
        smallEStep_val_ccon_cons envc env' s1c v cn vs' ec esc hcheckStep
      have hleft := Relation.ReflTransGen.tail hctx hstepRel
      let newframe : SmallCtxt := (.ccon cn (v :: vs') () esc, envc)
      have hmid := eStepAddCtxt s1c envc (.exp ec) [] s3c env'c e' c'
        [newframe] hstepHead
      have hfin := Relation.ReflTransGen.trans hleft hmid
      have hstepFin := eSingleErrorAddCtxtOptimise env'c s3c e' c' [newframe]
        ac habortHead
      exact ⟨env'c, e', c' ++ [newframe], hfin, hstepFin⟩
  | @consAbortTail ac s1c envc ec esc env'c s2c vc s3c hstepHead hlist ih =>
      intro e v err cn vs' env' s1 s3 a hprem
      obtain ⟨hcheck, hr, hstepExt⟩ := hprem
      cases hr
      have hcheckStep : doConCheck envc.c cn
          (vs'.length + 1 + 1 + esc.length) = true := by
        have heq : vs'.length + 1 + 1 + esc.length =
            vs'.length + 1 + (ec :: esc).length := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hcheck
      have hcheckTail : doConCheck envc.c cn
          ((v :: vs').length + 1 + esc.length) = true := by
        have heq : (v :: vs').length + 1 + esc.length =
            vs'.length + 1 + (ec :: esc).length := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hcheck
      let frame : SmallCtxt := (.ccon cn vs' () (ec :: esc), envc)
      have hctx := eStepAddCtxt s1 envc e [] s1c env' (.val v) [] [frame]
        hstepExt
      have hstepRel : smallEStepReln (env', s1c, .val v, [frame])
          (envc, s1c, .exp ec, [(.ccon cn (v :: vs') () esc, envc)]) :=
        smallEStep_val_ccon_cons envc env' s1c v cn vs' ec esc hcheckStep
      have hleft := Relation.ReflTransGen.tail hctx hstepRel
      have htail := ih (.exp ec) vc err cn (v :: vs') env'c s1c s3c ac
        ⟨hcheckTail, rfl, hstepHead⟩
      rcases htail with ⟨env'', e'', c'', hrtcTail, habortTail⟩
      exact ⟨env'', e'', c'', Relation.ReflTransGen.trans hleft hrtcTail,
        habortTail⟩

/-- HOL `Inductive small_eval_match`
    (`smallStepPropsScript.sml:568-590`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_match" 568]
inductive SmallEvalMatch {σ : Type} :
    SemEnv Value → (Store Value × HolFfiState σ) → Value →
      List (Pat × AstHOL.Exp) → Value →
      (Store Value × HolFfiState σ) × Result Value Value → Prop where
  | nil (env : SemEnv Value) (s : Store Value × HolFfiState σ)
      (err_v : Value) (v : Value) :
      SmallEvalMatch env s v [] err_v (s, .err (.raise err_v))
  | match {env' : List (VarN × Value)} {env : SemEnv Value}
      {s : Store Value × HolFfiState σ} {p : Pat} {e : AstHOL.Exp}
      {pes : List (Pat × AstHOL.Exp)}
      {r : (Store Value × HolFfiState σ) × Result Value Value}
      {v err_v : Value}
      (hdistinct : (patBindings p).Nodup)
      (hpmatch : pmatch env.c s.1 p v [] = .match env')
      (heval : smallEval { env with v := nsAppend (alistToNs env') env.v }
        s e [] r) :
      SmallEvalMatch env s v ((p, e) :: pes) err_v r
  | noMatch {env : SemEnv Value} {s : Store Value × HolFfiState σ}
      {e : AstHOL.Exp} {p : Pat} {pes : List (Pat × AstHOL.Exp)}
      {r : (Store Value × HolFfiState σ) × Result Value Value}
      {v err_v : Value}
      (hdistinct : (patBindings p).Nodup)
      (hpmatch : pmatch env.c s.1 p v [] = .noMatch)
      (hmatch : SmallEvalMatch env s v pes err_v r) :
      SmallEvalMatch env s v ((p, e) :: pes) err_v r
  | badDistinct {env : SemEnv Value} {s : Store Value × HolFfiState σ}
      {p : Pat} {e : AstHOL.Exp} {pes : List (Pat × AstHOL.Exp)}
      {v err_v : Value}
      (hnot : ¬ (patBindings p).Nodup) :
      SmallEvalMatch env s v ((p, e) :: pes) err_v
        (s, .err (.abort .typeError))
  | typeError {env : SemEnv Value} {s : Store Value × HolFfiState σ}
      {p : Pat} {e : AstHOL.Exp} {pes : List (Pat × AstHOL.Exp)}
      {v err_v : Value}
      (hpmatch : pmatch env.c s.1 p v [] = .typeError) :
      SmallEvalMatch env s v ((p, e) :: pes) err_v
        (s, .err (.abort .typeError))

/-- HOL `Definition alt_small_eval_def` (`smallStepPropsScript.sml:592-602`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "alt_small_eval_def" 592]
def altSmallEval {σ : Type} (env : SemEnv Value)
    (s1 : Store Value × HolFfiState σ) (e : ExpValExn)
    (c : List SmallCtxt)
    (r : (Store Value × HolFfiState σ) × Result Value Value) : Prop :=
  match r with
  | (s2, .val v) =>
      ∃ env', Relation.ReflTransGen smallEStepReln
        (env, s1, e, c) (env', s2, .val v, [])
  | (s2, .err (.raise err_v)) =>
      ∃ env', Relation.ReflTransGen smallEStepReln
        (env, s1, e, c) (env', s2, .exn err_v, [])
  | (s2, .err (.abort a)) =>
      ∃ env' e' c', Relation.ReflTransGen smallEStepReln
        (env, s1, e, c) (env', s2, e', c') ∧
        smallEStep (env', s2, e', c') = .eabort a

private theorem altSmallEval_exp_eq_smallEval {σ : Type}
    (env : SemEnv Value) (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (c : List SmallCtxt)
    (r : (Store Value × HolFfiState σ) × Result Value Value) :
    altSmallEval env s (.exp e) c r ↔ smallEval env s e c r := by
  rcases r with ⟨sr, res⟩
  cases res with
  | val v => simp only [altSmallEval, smallEval]
  | err err =>
      cases err with
      | raise v => simp only [altSmallEval, smallEval]
      | abort a => simp only [altSmallEval, smallEval]

private theorem altSmallEval_val_cons_step {σ : Type}
    (env env1 : SemEnv Value) (s s1 : Store Value × HolFfiState σ)
    (v : Value) (frame : SmallCtxt) (rest : List SmallCtxt)
    (ev1 : ExpValExn) (c1 : List SmallCtxt)
    (h : smallEStep (env, s, .val v, frame :: rest) =
      .estep (env1, s1, ev1, c1))
    (r : (Store Value × HolFfiState σ) × Result Value Value) :
    altSmallEval env s (.val v) (frame :: rest) r ↔
      altSmallEval env1 s1 ev1 c1 r := by
  have hstep : smallEStepReln (env, s, .val v, frame :: rest)
      (env1, s1, ev1, c1) := h
  rcases r with ⟨sr, res⟩
  cases res with
  | val v' =>
      simp only [altSmallEval]
      constructor
      · rintro ⟨env2, hrtc⟩
        have hne : ((env, s, ExpValExn.val v, frame :: rest) : SmallStepState σ) ≠
            ((env2, sr, ExpValExn.val v', []) : SmallStepState σ) := by
          intro heq
          cases heq
        exact ⟨env2, (rtc_smallEStepReln_step_iff_of_ne hstep hne).mp hrtc⟩
      · rintro ⟨env2, hrtc⟩
        have hne : ((env, s, ExpValExn.val v, frame :: rest) : SmallStepState σ) ≠
            ((env2, sr, ExpValExn.val v', []) : SmallStepState σ) := by
          intro heq
          cases heq
        exact ⟨env2, (rtc_smallEStepReln_step_iff_of_ne hstep hne).mpr hrtc⟩
  | err err =>
      cases err with
      | raise v' =>
          simp only [altSmallEval]
          constructor
          · rintro ⟨env2, hrtc⟩
            have hne : ((env, s, ExpValExn.val v, frame :: rest) : SmallStepState σ) ≠
                ((env2, sr, ExpValExn.exn v', []) : SmallStepState σ) := by
              intro heq
              cases heq
            exact ⟨env2, (rtc_smallEStepReln_step_iff_of_ne hstep hne).mp hrtc⟩
          · rintro ⟨env2, hrtc⟩
            have hne : ((env, s, ExpValExn.val v, frame :: rest) : SmallStepState σ) ≠
                ((env2, sr, ExpValExn.exn v', []) : SmallStepState σ) := by
              intro heq
              cases heq
            exact ⟨env2, (rtc_smallEStepReln_step_iff_of_ne hstep hne).mpr hrtc⟩
      | abort a0 =>
          simp only [altSmallEval]
          constructor
          · rintro ⟨env2, e2, c2, hrtc, habort⟩
            have hne : ((env, s, ExpValExn.val v, frame :: rest) : SmallStepState σ) ≠
                ((env2, sr, e2, c2) : SmallStepState σ) := by
              intro heq
              cases heq
              rw [h] at habort
              cases habort
            exact ⟨env2, e2, c2,
              (rtc_smallEStepReln_step_iff_of_ne hstep hne).mp hrtc, habort⟩
          · rintro ⟨env2, e2, c2, hrtc, habort⟩
            have hne : ((env, s, ExpValExn.val v, frame :: rest) : SmallStepState σ) ≠
                ((env2, sr, e2, c2) : SmallStepState σ) := by
              intro heq
              cases heq
              rw [h] at habort
              cases habort
            exact ⟨env2, e2, c2,
              (rtc_smallEStepReln_step_iff_of_ne hstep hne).mpr hrtc, habort⟩

/-- HOL `small_eval_match_thm` (`smallStepPropsScript.sml:604`).
    Proof-length note: HOL's proof is 55 lines; this port is about 2.2x that
    with the private altSmallEval helpers counted, because the match-result
    cases and step equations are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_match_thm" 604]
theorem smallEvalMatchThm {σ : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : (Store Value × HolFfiState σ) × Result Value Value),
      SmallEvalMatch env s v pes err_v r →
      ∀ (env2 : SemEnv Value),
        altSmallEval env2 s (.val v) [(.cmat () pes err_v, env)] r := by
  intro env s v pes err_v r h
  induction h with
  | nil env s err_v v =>
      intro env2
      simp only [altSmallEval]
      refine ⟨env, Relation.ReflTransGen.single ?_⟩
      simp [smallEStepReln, smallEStep, smallContinue]
  | @«match» env' env s p e pes r v err_v hdistinct hpmatch heval =>
      intro env2
      let envWith : SemEnv Value :=
        { env with v := nsAppend (alistToNs env') env.v }
      have hstep : smallEStep (env2, s, .val v,
          [(.cmat () ((p, e) :: pes) err_v, env)]) =
          .estep (envWith, s, .exp e, []) := by
        simp [smallEStep, smallContinue, hdistinct, hpmatch, envWith]
      rw [altSmallEval_val_cons_step env2 envWith s s v
        (.cmat () ((p, e) :: pes) err_v, env) [] (.exp e) [] hstep r]
      exact (altSmallEval_exp_eq_smallEval envWith s e [] r).mpr heval
  | @noMatch env s e p pes r v err_v hdistinct hpmatch hmatch ih =>
      intro env2
      let frame : SmallCtxt := (.cmat () ((p, e) :: pes) err_v, env)
      have hstep : smallEStep (env2, s, .val v, [frame]) =
          .estep (env, s, .val v, [(.cmat () pes err_v, env)]) := by
        simp [smallEStep, smallContinue, hdistinct, hpmatch, frame]
      rw [altSmallEval_val_cons_step env2 env s s v frame []
        (.val v) [(.cmat () pes err_v, env)] hstep r]
      exact ih env
  | @badDistinct env s p e pes v err_v hnot =>
      intro env2
      let ctx : List SmallCtxt := [(.cmat () ((p, e) :: pes) err_v, env)]
      have hstep : smallEStep (env2, s, .val v, ctx) = .eabort .typeError := by
        simp only [smallEStep, smallContinue, ctx]
        rw [ite_eq_right hnot]
      simp only [altSmallEval]
      exact ⟨env2, .val v, ctx, Relation.ReflTransGen.refl, hstep⟩
  | @typeError env s p e pes v err_v hpmatch =>
      intro env2
      let ctx : List SmallCtxt := [(.cmat () ((p, e) :: pes) err_v, env)]
      have hstep : smallEStep (env2, s, .val v, ctx) = .eabort .typeError := by
        simp only [smallEStep, smallContinue, ctx]
        by_cases h : (patBindings p).Nodup
        · rw [ite_eq_left h, hpmatch]
        · rw [ite_eq_right h]
      simp only [altSmallEval]
      exact ⟨env2, .val v, ctx, Relation.ReflTransGen.refl, hstep⟩

private theorem doOpApp_eq_none_of_length_ne_two {vs : List Value}
    (h : vs.length ≠ 2) : doOpApp vs = none := by
  cases vs with
  | nil => simp [doOpApp]
  | cons a t =>
      cases t with
      | nil => simp [doOpApp]
      | cons b t2 =>
          cases t2 with
          | nil => exact (h (by simp)).elim
          | cons c t3 => simp [doOpApp]

/-- HOL `small_eval_opapp_err` (`smallStepPropsScript.sml:666`).
    Proof-length note: HOL's proof is 14 lines; this port is about 3.9x that
    with the shared private `doOpApp_eq_none_of_length_ne_two` helper counted
    (45 own lines), because Lean decomposes the `doOpApp` list cases and error
    result without the HOL `every_case_tac` automation. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_opapp_err" 666]
theorem smallEvalOpappErr {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (es : List AstHOL.Exp)
      (res : (Store Value × HolFfiState α) × Result (List Value) Value),
      SmallEvalList env s es res →
      ∀ (s' : Store Value × HolFfiState α) (vs : List Value),
        res = (s', .val vs) →
        ∀ (env0 : SemEnv Value) (v1 : Value) (v0 : List Value),
          es.length + v0.length ≠ 1 →
          ∃ (env' : SemEnv Value) (e' : ExpValExn) (c' : List SmallCtxt),
            Relation.ReflTransGen smallEStepReln
              (env0, s, .val v1, [(.capp .opapp v0 () es, env)])
              (env', s', e', c') ∧
            smallEStep (env', s', e', c') = .eabort .typeError := by
  intro env s es res h
  induction h with
  | nil envc sc =>
      intro s' vs hr env0 v1 v0 hlen
      cases hr
      simp only [List.length_nil, Nat.zero_add] at hlen
      have hnone : doOpApp (v1 :: v0) = none := by
        apply doOpApp_eq_none_of_length_ne_two
        simp only [List.length_cons]
        omega
      let frame : SmallCtxt := (.capp .opapp v0 () [], envc)
      refine ⟨env0, .val v1, [frame], Relation.ReflTransGen.refl, ?_⟩
      simp [smallEStep, smallContinue, smallApplication, getOpClass, hnone, frame]
  | @consVal s1c envc ec esc vc vsc s2c s3c env'c hhead hlist ih =>
      intro s' vs hr env0 v1 v0 hlen
      cases hr
      have hlenTail : esc.length + (v1 :: v0).length ≠ 1 := by
        simp only [List.length_cons] at hlen ⊢
        omega
      let frame : SmallCtxt := (.capp .opapp v0 () (ec :: esc), envc)
      have hstep0 : smallEStepReln
          (env0, s1c, .val v1, [frame])
          (envc, s1c, .exp ec,
            [(.capp .opapp (v1 :: v0) () esc, envc)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallPush, frame]
      let frame2 : SmallCtxt := (.capp .opapp (v1 :: v0) () esc, envc)
      have hheadCtx := eStepAddCtxt s1c envc (.exp ec) [] s2c env'c
        (.val vc) [] [frame2] hhead
      have hleft := Relation.ReflTransGen.head hstep0 hheadCtx
      have htail := ih s3c vsc rfl env'c vc (v1 :: v0) hlenTail
      rcases htail with ⟨env'', e'', c'', hrtcTail, habortTail⟩
      exact ⟨env'', e'', c'', Relation.ReflTransGen.trans hleft hrtcTail,
        habortTail⟩
  | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstepHead =>
      intro s' vs hr env0 v1 v0 hlen
      cases hr
  | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc hstepHead hlist ih =>
      intro s' vs hr env0 v1 v0 hlen
      cases hr
  | @consAbortStep a s1c envc ec esc e' c' env'c s3c hstepHead habortHead =>
      intro s' vs hr env0 v1 v0 hlen
      cases hr
  | @consAbortTail a s1c envc ec esc env'c s2c vc s3c hstepHead hlist ih =>
      intro s' vs hr env0 v1 v0 hlen
      cases hr

private theorem smallApplication_abort_ne_timeout {σ : Type} (op : Op)
    (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (vs : List Value) (c : List SmallCtxt) (a : Abort)
    (h : smallApplication op env s vs c = .eabort a) :
    a ≠ .timeoutError := by
  intro hto
  subst hto
  unfold smallApplication at h
  case_eqs at h
  grind [doApp_not_timeout]

private theorem smallContinue_abort_ne_timeout {σ : Type}
    (s : Store Value × HolFfiState σ) (v : Value)
    (cs : List SmallCtxt) (a : Abort)
    (h : smallContinue s v cs = .eabort a) :
    a ≠ .timeoutError := by
  intro hto
  subst hto
  unfold smallContinue at h
  case_eqs at h
  exact (smallApplication_abort_ne_timeout _ _ _ _ _ _ h) rfl

private theorem smallEStep_abort_ne_timeout {σ : Type}
    (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (ev : ExpValExn) (c : List SmallCtxt) (a : Abort)
    (h : smallEStep (env, s, ev, c) = .eabort a) :
    a ≠ .timeoutError := by
  intro hto
  subst hto
  cases ev with
  | val v =>
      simp only [smallEStep] at h
      exact (smallContinue_abort_ne_timeout s v c .timeoutError h) rfl
  | exp e =>
      unfold smallEStep at h
      case_eqs at h
      exact (smallApplication_abort_ne_timeout _ _ _ _ _ _ h) rfl
  | exn v =>
      unfold smallEStep at h
      case_eqs at h

/-- HOL `step_e_not_timeout` (`smallStepPropsScript.sml:782`).
    Proof-length note: HOL's proof is 8 lines; this port is about 3x that with
    the private abort-not-timeout helpers counted, because the continue,
    application and expression abort cases are unfolded explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "step_e_not_timeout" 782]
theorem stepENotTimeout {α : Type} :
    ∀ (env' : SemEnv Value) (s3 : Store Value × HolFfiState α)
      (e' : ExpValExn) (c' : List SmallCtxt) (a : Abort),
      smallEStep (env', s3, e', c') = .eabort a → a ≠ .timeoutError := by
  intro env' s3 e' c' a h
  exact smallEStep_abort_ne_timeout env' s3 e' c' a h

/-- HOL `small_eval_list_not_timeout` (`smallStepPropsScript.sml:795`).
    Proof-length note: HOL's proof is 2 lines, and this port is about 7x that,
    because Lean inducts on `SmallEvalList` and propagates the
    abort-not-timeout invariant through the explicit evaluator step result. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_list_not_timeout" 795]
theorem smallEvalListNotTimeout {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (es : List AstHOL.Exp)
      (res : (Store Value × HolFfiState α) × Result (List Value) Value),
      SmallEvalList env s es res →
      res.2 ≠ .err (.abort .timeoutError) := by
  intro env s es res h
  induction h with
  | nil env s => simp
  | @consVal s1 envc ec esc vc vsc s2 s3 env' hstep hlist ih => simp
  | @consRaiseExn s1 envc ec esc env' s3 err_v hstep => simp
  | @consRaiseTail s1 envc ec esc env' s2 s3 vc err_v hstep hlist ih => simp
  | @consAbortStep a s1 envc ec esc e' c' env' s3 hstep habort =>
      simp only
      intro heq
      have hne := stepENotTimeout env' s3 e' c' a habort
      cases heq
      exact hne rfl
  | @consAbortTail a s1 envc ec esc env' s2 vc s3 hstep hlist ih =>
      exact ih

/-- HOL `small_eval_list_app_type_error` (`smallStepPropsScript.sml:803`).
    Proof-length note: HOL's proof is 17 lines, and this port is about 3x that,
    because Lean inducts explicitly on `SmallEvalList` and cases each
    application step/result shape, retaining HOL's curried premise order. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_list_app_type_error" 803]
theorem smallEvalListAppTypeError {α β : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (es : List AstHOL.Exp)
      (res : (Store Value × HolFfiState α) × Result (List Value) Value),
      SmallEvalList env s es res →
      ∀ (s' : Store Value × HolFfiState α) (_err : β) (a : Abort),
        res = (s', .err (.abort a)) →
        ∀ (op : Op) (env0 : SemEnv Value) (v1 : Value) (v0 : List Value),
          ∃ (env' : SemEnv Value) (e' : ExpValExn) (c' : List SmallCtxt),
            Relation.ReflTransGen smallEStepReln
              (env0, s, .val v1, [(.capp op v0 () es, env)])
              (env', s', e', c') ∧
            smallEStep (env', s', e', c') = .eabort a := by
  intro env s es res h
  induction h with
  | nil envc sc =>
      intro s' _err a hres op env0 v1 v0
      cases hres
  | @consVal s1c envc ec esc vc vsc s2c s3c env'c hhead hlist ih =>
      intro s' _err a hres op env0 v1 v0
      cases hres
  | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstepHead =>
      intro s' _err a hres op env0 v1 v0
      cases hres
  | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc hstepHead hlist ih =>
      intro s' _err a hres op env0 v1 v0
      cases hres
  | @consAbortStep ac s1c envc ec esc e' c' env'c s3c hstepHead habortHead =>
      intro s' _err a hres op env0 v1 v0
      cases hres
      let frame : SmallCtxt := (.capp op v0 () (ec :: esc), envc)
      have hstep0 : smallEStepReln
          (env0, s1c, .val v1, [frame])
          (envc, s1c, .exp ec,
            [(.capp op (v1 :: v0) () esc, envc)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallPush, frame]
      let newframe : SmallCtxt := (.capp op (v1 :: v0) () esc, envc)
      have hmid := eStepAddCtxt s1c envc (.exp ec) [] s3c env'c e' c'
        [newframe] hstepHead
      have hleft := Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single hstep0) hmid
      have hstepFin := eSingleErrorAddCtxtOptimise env'c s3c e' c' [newframe]
        ac habortHead
      exact ⟨env'c, e', c' ++ [newframe], hleft, hstepFin⟩
  | @consAbortTail ac s1c envc ec esc env'c s2c vc s3c hstepHead hlist ih =>
      intro s' _err a hres op env0 v1 v0
      cases hres
      let frame : SmallCtxt := (.capp op v0 () (ec :: esc), envc)
      have hstep0 : smallEStepReln
          (env0, s1c, .val v1, [frame])
          (envc, s1c, .exp ec,
            [(.capp op (v1 :: v0) () esc, envc)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallPush, frame]
      let frame2 : SmallCtxt := (.capp op (v1 :: v0) () esc, envc)
      have hheadCtx := eStepAddCtxt s1c envc (.exp ec) [] s2c env'c
        (.val vc) [] [frame2] hstepHead
      have hleft := Relation.ReflTransGen.head hstep0 hheadCtx
      have htail := ih s3c _err ac rfl op env'c vc (v1 :: v0)
      rcases htail with ⟨env'', e'', c'', hrtcTail, habortTail⟩
      exact ⟨env'', e'', c'', Relation.ReflTransGen.trans hleft hrtcTail,
        habortTail⟩

/-- HOL `small_eval_list_app_error` (`smallStepPropsScript.sml:832`).
    The HOL existential witness `env'' : β` is unused in the conclusion and
    has an unconstrained independent type, so it is omitted as vacuous.
    Proof-length note: HOL's proof is 18 lines, and this port is about 3x that,
    because Lean inducts explicitly on `SmallEvalList` and cases each
    application step/result shape, omitting HOL's vacuous `env''` witness. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_list_app_error" 832]
theorem smallEvalListAppError {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (es : List AstHOL.Exp)
      (res : (Store Value × HolFfiState α) × Result (List Value) Value),
      SmallEvalList env s es res →
      ∀ (s' : Store Value × HolFfiState α) (v : Value),
        res = (s', .err (.raise v)) →
        ∀ (op : Op) (env0 : SemEnv Value) (v1 : Value) (v0 : List Value),
          ∃ env' : SemEnv Value,
            Relation.ReflTransGen smallEStepReln
              (env0, s, .val v1, [(.capp op v0 () es, env)])
              (env', s', .exn v, []) := by
  intro env s es res h
  induction h with
  | nil envc sc =>
      intro s' v hres op env0 v1 v0
      cases hres
  | @consVal s1c envc ec esc vc vsc s2c s3c env'c hhead hlist ih =>
      intro s' v hres op env0 v1 v0
      cases hres
  | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstepHead =>
      intro s' v hres op env0 v1 v0
      cases hres
      let frame : SmallCtxt := (.capp op v0 () (ec :: esc), envc)
      have hstep0 : smallEStepReln
          (env0, s1c, .val v1, [frame])
          (envc, s1c, .exp ec,
            [(.capp op (v1 :: v0) () esc, envc)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallPush, frame]
      let newframe : SmallCtxt := (.capp op (v1 :: v0) () esc, envc)
      have hmid := eStepAddCtxt s1c envc (.exp ec) [] s3c env'c
        (.exn err_vc) [] [newframe] hstepHead
      have hleft := Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single hstep0) hmid
      have hnot : ∀ x ∈ [newframe], ¬ ∃ (pes : List (Pat × AstHOL.Exp))
          (env'' : SemEnv Value), x = (.chandle () pes, env'') := by
        intro x hx hex
        simp only [List.mem_singleton] at hx
        subst hx
        rcases hex with ⟨pes, env'', heq⟩
        have hnc : newframe = (.capp op (v1 :: v0) () esc, envc) := rfl
        rw [hnc] at heq
        cases heq
      have hraise := eStepRaiseLemma s3c env'c () [newframe] err_vc
        ⟨hnot, by simp⟩
      exact ⟨env'c, Relation.ReflTransGen.trans hleft hraise⟩
  | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc hstepHead hlist ih =>
      intro s' v hres op env0 v1 v0
      cases hres
      let frame : SmallCtxt := (.capp op v0 () (ec :: esc), envc)
      have hstep0 : smallEStepReln
          (env0, s1c, .val v1, [frame])
          (envc, s1c, .exp ec,
            [(.capp op (v1 :: v0) () esc, envc)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallPush, frame]
      let frame2 : SmallCtxt := (.capp op (v1 :: v0) () esc, envc)
      have hheadCtx := eStepAddCtxt s1c envc (.exp ec) [] s2c env'c
        (.val vc) [] [frame2] hstepHead
      have hleft := Relation.ReflTransGen.head hstep0 hheadCtx
      have htail := ih s3c err_vc rfl op env'c vc (v1 :: v0)
      rcases htail with ⟨env'', hrtcTail⟩
      exact ⟨env'', Relation.ReflTransGen.trans hleft hrtcTail⟩
  | @consAbortStep a s1c envc ec esc e' c' env'c s3c hstepHead habortHead =>
      intro s' v hres op env0 v1 v0
      cases hres
  | @consAbortTail a s1c envc ec esc env'c s2c vc s3c hstepHead hlist ih =>
      intro s' v hres op env0 v1 v0
      cases hres

private theorem doArith_eq_none_of_length_gt_three (action : Arith)
    (typ : PrimType) (values : List Value) (hlen : values.length > 3) :
    doArith action typ values = none := by
  cases values with
  | nil => simp at hlen
  | cons a t1 =>
    cases t1 with
    | nil => simp at hlen
    | cons b t2 =>
      cases t2 with
      | nil => simp at hlen
      | cons c t3 =>
        cases t3 with
        | nil => simp at hlen
        | cons d rest =>
          cases typ with
          | float64T =>
              cases action
              all_goals simp [doArith]
          | intT =>
              cases action
              all_goals simp [doArith]
          | charT => simp [doArith]
          | strT => simp [doArith]
          | boolT =>
              cases action
              all_goals simp [doArith]
          | wordT ws =>
              cases ws with
              | w8 => simp [doArith]
              | w64 => simp [doArith]

private theorem doApp_none_of_length_gt_three {σ : Type}
    (state : Store Value × HolFfiState σ) (op : Op) (values : List Value)
    (hlen : values.length > 3)
    (hop : op ≠ .opapp ∧ op ≠ .aallocFixed ∧ op ≠ .copyStrStr ∧
      op ≠ .copyStrAw8 ∧ op ≠ .copyAw8Str ∧ op ≠ .copyAw8Aw8 ∧
      op ≠ .arith .fma .float64T) :
    doApp state op values = none := by
  cases values with
  | nil => simp at hlen
  | cons a t1 =>
    cases t1 with
    | nil => simp at hlen
    | cons b t2 =>
      cases t2 with
      | nil => simp at hlen
      | cons c t3 =>
        cases t3 with
        | nil => simp at hlen
        | cons d rest =>
          cases op with
          | arith action typ =>
              have hda := doArith_eq_none_of_length_gt_three action typ
                (a :: b :: c :: d :: rest) (by
                  simp only [List.length_cons]
                  omega)
              simp [doApp, hda]
          | shift ws sh n =>
              cases ws with
              | w8 => simp [doApp, doAppBasic, doAppNumericCore]
              | w64 => simp [doApp, doAppBasic, doAppNumericCore]
          | thunkOp t =>
              cases t with
              | allocThunk m =>
                  simp [doApp, doAppBasic, doAppNumericCore, thunkOp]
              | updateThunk m =>
                  simp [doApp, doAppBasic, doAppNumericCore, thunkOp]
              | forceThunk =>
                  simp [doApp, doAppBasic, doAppNumericCore, thunkOp]
          | _ =>
              simp_all [doApp, doAppBasic, doAppNumericCore]

private theorem doApp_none_of_length_gt_five {σ : Type}
    (state : Store Value × HolFfiState σ) (op : Op) (values : List Value)
    (hlen : values.length > 5)
    (hop : op ≠ .opapp ∧ op ≠ .aallocFixed) :
    doApp state op values = none := by
  cases values with
  | nil => simp at hlen
  | cons a t1 =>
    cases t1 with
    | nil => simp at hlen
    | cons b t2 =>
      cases t2 with
      | nil => simp at hlen
      | cons c t3 =>
        cases t3 with
        | nil => simp at hlen
        | cons d t4 =>
          cases t4 with
          | nil => simp at hlen
          | cons e t5 =>
            cases t5 with
            | nil => simp at hlen
            | cons f rest =>
              cases op with
              | arith action typ =>
                  have hda := doArith_eq_none_of_length_gt_three action typ
                    (a :: b :: c :: d :: e :: f :: rest)
                    (by
                      simp only [List.length_cons]
                      omega)
                  simp [doApp, hda]
              | shift ws sh n =>
                  cases ws with
                  | w8 => simp [doApp, doAppBasic, doAppNumericCore]
                  | w64 => simp [doApp, doAppBasic, doAppNumericCore]
              | thunkOp t =>
                  cases t with
                  | allocThunk m =>
                      simp [doApp, doAppBasic, doAppNumericCore, thunkOp]
                  | updateThunk m =>
                      simp [doApp, doAppBasic, doAppNumericCore, thunkOp]
                  | forceThunk =>
                      simp [doApp, doAppBasic, doAppNumericCore, thunkOp]
              | _ =>
                  simp_all [doApp, doAppBasic, doAppNumericCore]

private theorem smallApplication_eq_typeError_of_length_gt_three {σ : Type}
    (op : Op) (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (values : List Value) (c : List SmallCtxt)
    (hlen : values.length > 3)
    (hop : op ≠ .opapp ∧ op ≠ .aallocFixed ∧ op ≠ .copyStrStr ∧
      op ≠ .copyStrAw8 ∧ op ≠ .copyAw8Str ∧ op ≠ .copyAw8Aw8 ∧
      op ≠ .arith .fma .float64T) :
    smallApplication op env s values c = .eabort .typeError := by
  have hlen2 : values.length ≠ 2 := by omega
  have hdoOp : doOpApp values = none := doOpApp_eq_none_of_length_ne_two hlen2
  have hdoApp : doApp s op values = none :=
    doApp_none_of_length_gt_three s op values hlen hop
  unfold smallApplication
  cases hclass : getOpClass op with
  | funApp => rw [hdoOp]
  | force =>
      cases values with
      | nil => simp at hlen
      | cons a t1 =>
          cases t1 with
          | nil => simp at hlen
          | cons b t2 =>
              cases t2 with
              | nil => simp at hlen
              | cons c t3 =>
                  cases t3 with
                  | nil => simp at hlen
                  | cons d rest => simp
  | evalOp => rw [hdoApp]
  | simple => rw [hdoApp]

private theorem smallApplication_eq_typeError_of_length_gt_five {σ : Type}
    (op : Op) (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (values : List Value) (c : List SmallCtxt)
    (hlen : values.length > 5)
    (hop : op ≠ .opapp ∧ op ≠ .aallocFixed) :
    smallApplication op env s values c = .eabort .typeError := by
  have hlen2 : values.length ≠ 2 := by omega
  have hdoOp : doOpApp values = none := doOpApp_eq_none_of_length_ne_two hlen2
  have hdoApp : doApp s op values = none :=
    doApp_none_of_length_gt_five s op values hlen hop
  unfold smallApplication
  cases hclass : getOpClass op with
  | funApp => rw [hdoOp]
  | force =>
      cases values with
      | nil => simp at hlen
      | cons a t1 =>
          cases t1 with
          | nil => simp at hlen
          | cons b t2 =>
              cases t2 with
              | nil => simp at hlen
              | cons c t3 =>
                  cases t3 with
                  | nil => simp at hlen
                  | cons d rest => simp
  | evalOp => rw [hdoApp]
  | simple => rw [hdoApp]

/-- HOL `small_eval_app_err` (`smallStepPropsScript.sml:693`).
    Proof-length note: HOL's proof is 28 lines; this port is about 5x that with
    the private doApp and application type-error helpers counted, because the
    operation and argument-shape cases are all explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_app_err" 693]
theorem smallEvalAppErr {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (es : List AstHOL.Exp)
      (res : (Store Value × HolFfiState α) × Result (List Value) Value),
      SmallEvalList env s es res →
      ∀ (s' : Store Value × HolFfiState α) (vs : List Value),
        res = (s', .val vs) →
        ∀ (op : Op) (env0 : SemEnv Value) (v1 : Value) (v0 : List Value),
          es.length + v0.length > 2 ∧
            op ≠ .opapp ∧ op ≠ .aallocFixed ∧ op ≠ .copyStrStr ∧
            op ≠ .copyStrAw8 ∧ op ≠ .copyAw8Str ∧ op ≠ .copyAw8Aw8 ∧
            op ≠ .arith .fma .float64T →
          ∃ (env' : SemEnv Value) (e' : ExpValExn) (c' : List SmallCtxt),
            Relation.ReflTransGen smallEStepReln
              (env0, s, .val v1, [(.capp op v0 () es, env)])
              (env', s', e', c') ∧
            smallEStep (env', s', e', c') = .eabort .typeError := by
  intro env s es res h
  induction h with
  | nil envc sc =>
      intro s' vs hr op env0 v1 v0 hprem
      obtain ⟨hlen, hop⟩ := hprem
      cases hr
      simp only [List.length_nil, Nat.zero_add] at hlen
      have hlenArgs : (v1 :: v0).length > 3 := by
        simp only [List.length_cons]
        omega
      have happ := smallApplication_eq_typeError_of_length_gt_three op envc sc
        (v1 :: v0) [] hlenArgs hop
      let frame : SmallCtxt := (.capp op v0 () [], envc)
      refine ⟨env0, .val v1, [frame], Relation.ReflTransGen.refl, ?_⟩
      simp [smallEStep, smallContinue, happ, frame]
  | @consVal s1c envc ec esc vc vsc s2c s3c env'c hhead hlist ih =>
      intro s' vs hr op env0 v1 v0 hprem
      obtain ⟨hlen, hop⟩ := hprem
      cases hr
      have hlenTail : esc.length + (v1 :: v0).length > 2 := by
        simp only [List.length_cons] at hlen ⊢
        omega
      let frame : SmallCtxt := (.capp op v0 () (ec :: esc), envc)
      have hstep0 : smallEStepReln
          (env0, s1c, .val v1, [frame])
          (envc, s1c, .exp ec,
            [(.capp op (v1 :: v0) () esc, envc)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallPush, frame]
      let frame2 : SmallCtxt := (.capp op (v1 :: v0) () esc, envc)
      have hheadCtx := eStepAddCtxt s1c envc (.exp ec) [] s2c env'c
        (.val vc) [] [frame2] hhead
      have hleft := Relation.ReflTransGen.head hstep0 hheadCtx
      have htail := ih s3c vsc rfl op env'c vc (v1 :: v0) ⟨hlenTail, hop⟩
      rcases htail with ⟨env'', e'', c'', hrtcTail, habortTail⟩
      exact ⟨env'', e'', c'', Relation.ReflTransGen.trans hleft hrtcTail,
        habortTail⟩
  | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstepHead =>
      intro s' vs hr op env0 v1 v0 hprem
      cases hr
  | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc hstepHead hlist ih =>
      intro s' vs hr op env0 v1 v0 hprem
      cases hr
  | @consAbortStep a s1c envc ec esc e' c' env'c s3c hstepHead habortHead =>
      intro s' vs hr op env0 v1 v0 hprem
      cases hr
  | @consAbortTail a s1c envc ec esc env'c s2c vc s3c hstepHead hlist ih =>
      intro s' vs hr op env0 v1 v0 hprem
      cases hr

/-- HOL `small_eval_app_err_more` (`smallStepPropsScript.sml:737`).
    Proof-length note: HOL's proof is 29 lines; this port is about 5.1x that
    with the private doApp and application type-error helpers counted, because
    the operation and argument-shape cases are all explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_app_err_more" 737]
theorem smallEvalAppErrMore {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (es : List AstHOL.Exp)
      (res : (Store Value × HolFfiState α) × Result (List Value) Value),
      SmallEvalList env s es res →
      ∀ (s' : Store Value × HolFfiState α) (vs : List Value),
        res = (s', .val vs) →
        ∀ (op : Op) (env0 : SemEnv Value) (v1 : Value) (v0 : List Value),
          es.length + v0.length > 4 ∧ op ≠ .opapp ∧ op ≠ .aallocFixed →
          ∃ (env' : SemEnv Value) (e' : ExpValExn) (c' : List SmallCtxt),
            Relation.ReflTransGen smallEStepReln
              (env0, s, .val v1, [(.capp op v0 () es, env)])
              (env', s', e', c') ∧
            smallEStep (env', s', e', c') = .eabort .typeError := by
  intro env s es res h
  induction h with
  | nil envc sc =>
      intro s' vs hr op env0 v1 v0 hprem
      obtain ⟨hlen, hop⟩ := hprem
      cases hr
      simp only [List.length_nil, Nat.zero_add] at hlen
      have hlenArgs : (v1 :: v0).length > 5 := by
        simp only [List.length_cons]
        omega
      have happ := smallApplication_eq_typeError_of_length_gt_five op envc sc
        (v1 :: v0) [] hlenArgs hop
      let frame : SmallCtxt := (.capp op v0 () [], envc)
      refine ⟨env0, .val v1, [frame], Relation.ReflTransGen.refl, ?_⟩
      simp [smallEStep, smallContinue, happ, frame]
  | @consVal s1c envc ec esc vc vsc s2c s3c env'c hhead hlist ih =>
      intro s' vs hr op env0 v1 v0 hprem
      obtain ⟨hlen, hop⟩ := hprem
      cases hr
      have hlenTail : esc.length + (v1 :: v0).length > 4 := by
        simp only [List.length_cons] at hlen ⊢
        omega
      let frame : SmallCtxt := (.capp op v0 () (ec :: esc), envc)
      have hstep0 : smallEStepReln
          (env0, s1c, .val v1, [frame])
          (envc, s1c, .exp ec,
            [(.capp op (v1 :: v0) () esc, envc)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallPush, frame]
      let frame2 : SmallCtxt := (.capp op (v1 :: v0) () esc, envc)
      have hheadCtx := eStepAddCtxt s1c envc (.exp ec) [] s2c env'c
        (.val vc) [] [frame2] hhead
      have hleft := Relation.ReflTransGen.head hstep0 hheadCtx
      have htail := ih s3c vsc rfl op env'c vc (v1 :: v0) ⟨hlenTail, hop⟩
      rcases htail with ⟨env'', e'', c'', hrtcTail, habortTail⟩
      exact ⟨env'', e'', c'', Relation.ReflTransGen.trans hleft hrtcTail,
        habortTail⟩
  | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstepHead =>
      intro s' vs hr op env0 v1 v0 hprem
      cases hr
  | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc hstepHead hlist ih =>
      intro s' vs hr op env0 v1 v0 hprem
      cases hr
  | @consAbortStep a s1c envc ec esc e' c' env'c s3c hstepHead habortHead =>
      intro s' vs hr op env0 v1 v0 hprem
      cases hr
  | @consAbortTail a s1c envc ec esc env'c s2c vc s3c hstepHead hlist ih =>
      intro s' vs hr op env0 v1 v0 hprem
      cases hr

/-- HOL `Inductive e_step_to_match` (`smallStepPropsScript.sml:873-884`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_to_match" 873]
inductive EStepToMatch {σ : Type} :
    SemEnv Value → (Store Value × HolFfiState σ) → Value →
      List (Pat × AstHOL.Exp) → (Store Value × HolFfiState σ) → Prop where
  | stepMatch {env : SemEnv Value} {s : Store Value × HolFfiState σ}
      {v : Value} {env' : List (VarN × Value)} {e : AstHOL.Exp}
      {env'' : SemEnv Value} {s' : Store Value × HolFfiState σ}
      {ev : ExpValExn} {cs : List SmallCtxt}
      {p : Pat} {pes : List (Pat × AstHOL.Exp)}
      (hdistinct : (patBindings p).Nodup)
      (hpmatch : pmatch env.c s.1 p v [] = .match env')
      (hrtc : Relation.ReflTransGen smallEStepReln
        ({ env with v := nsAppend (alistToNs env') env.v }, s, .exp e, [])
        (env'', s', ev, cs)) :
      EStepToMatch env s v ((p, e) :: pes) s'
  | stepNoMatch {env : SemEnv Value} {s : Store Value × HolFfiState σ}
      {v : Value} {e : AstHOL.Exp} {p : Pat}
      {pes : List (Pat × AstHOL.Exp)} {s' : Store Value × HolFfiState σ}
      (hdistinct : (patBindings p).Nodup)
      (hpmatch : pmatch env.c s.1 p v [] = .noMatch)
      (hmatch : EStepToMatch env s v pes s') :
      EStepToMatch env s v ((p, e) :: pes) s'

/-- HOL `e_step_to_match_Cmat` (`smallStepPropsScript.sml:886`).
    Proof-length note: HOL's proof is 5 lines, and this port is about 4x that,
    because Lean writes out the pmatch result cases and step closure
    composition explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_to_match_Cmat" 886]
theorem eStepToMatchCmat {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (v : Value) (pes : List (Pat × AstHOL.Exp))
      (s' : Store Value × HolFfiState α),
      EStepToMatch env s v pes s' →
      ∀ (env'' : SemEnv Value),
        ∃ (ev : ExpValExn) (env' : SemEnv Value) (cs : List SmallCtxt),
          Relation.ReflTransGen smallEStepReln
            (env'', s, .val v, [(.cmat () pes v, env)]) (env', s', ev, cs) := by
  intro env s v pes s' h
  induction h with
  | stepMatch hdistinct hpmatch hrtc =>
      rename_i env' e env'' st' ev cs p pes'
      intro env2
      have hstep : smallEStepReln
          (env2, s, .val v, [(.cmat () ((p, e) :: pes') v, env)])
          ({ env with v := nsAppend (alistToNs env') env.v },
            s, .exp e, []) := by
        simp [smallEStepReln, smallEStep, smallContinue, hdistinct, hpmatch]
      exact ⟨ev, env'', cs,
        Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep) hrtc⟩
  | stepNoMatch hdistinct hpmatch hmatch ih =>
      rename_i e p pes' st'
      intro env2
      have hstep : smallEStepReln
          (env2, s, .val v, [(.cmat () ((p, e) :: pes') v, env)])
          (env, s, .val v, [(.cmat () pes' v, env)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, hdistinct, hpmatch]
      rcases ih env with ⟨ev, env', cs, hrtc⟩
      exact ⟨ev, env', cs,
        Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep) hrtc⟩

private theorem smallEvalList_ccon_mid {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (left : List AstHOL.Exp) :
    ∀ (s sm : Store Value × HolFfiState σ) (vals : List Value),
      SmallEvalList env s (e :: left) (sm, .val vals) →
      ∀ (mid : AstHOL.Exp) (right : List AstHOL.Exp)
        (cn : Option (Ident ModN ConN)) (vs : List Value),
        doConCheck env.c cn (left.length + right.length + vs.length + 2) = true →
        Relation.ReflTransGen smallEStepReln
          (env, s, .exp e, [(.ccon cn vs () (left ++ mid :: right), env)])
          (env, sm, .exp mid,
            [(.ccon cn (vals.reverse ++ vs) () right, env)]) := by
  induction left generalizing e with
  | nil =>
      intro s sm vals hlist mid right cn vs hcheck
      cases hlist
      rename_i vc vs_tail s2c env'c hstep htail
      cases htail
      simp only [List.length_nil, Nat.zero_add] at hcheck
      let frame : SmallCtxt := (.ccon cn vs () (mid :: right), env)
      have hstepCtx := eStepAddCtxt s env (.exp e) [] sm env'c (.val vc)
        [] [frame] hstep
      have hcond : doConCheck env.c cn (vs.length + 1 + 1 + right.length) = true := by
        have heq : vs.length + 1 + 1 + right.length =
            right.length + vs.length + 2 := by omega
        rw [heq]
        exact hcheck
      have hstepRel : smallEStepReln (env'c, sm, .val vc, [frame])
          (env, sm, .exp mid, [(.ccon cn (vc :: vs) () right, env)]) :=
        smallEStep_val_ccon_cons env env'c sm vc cn vs mid right hcond
      have hleft := Relation.ReflTransGen.tail hstepCtx hstepRel
      simpa [frame, List.reverse_cons, List.reverse_nil, List.append_assoc]
        using hleft
  | cons h t ih =>
      intro s sm vals hlist mid right cn vs hcheck
      cases hlist
      rename_i vc vs_tail s2c env'c hstep htail
      let frame : SmallCtxt :=
        (.ccon cn vs () (h :: (t ++ mid :: right)), env)
      have hstepCtx := eStepAddCtxt s env (.exp e) [] s2c env'c (.val vc)
        [] [frame] hstep
      have hcond : doConCheck env.c cn
          (vs.length + 1 + 1 + (t ++ mid :: right).length) = true := by
        have heq : vs.length + 1 + 1 + (t ++ mid :: right).length =
            (h :: t).length + right.length + vs.length + 2 := by
          simp only [List.length_cons, List.length_append, List.length_cons]
          omega
        rw [heq]
        exact hcheck
      have hstepRel : smallEStepReln (env'c, s2c, .val vc, [frame])
          (env, s2c, .exp h,
            [(.ccon cn (vc :: vs) () (t ++ mid :: right), env)]) :=
        smallEStep_val_ccon_cons env env'c s2c vc cn vs h
          (t ++ mid :: right) hcond
      have hleft := Relation.ReflTransGen.tail hstepCtx hstepRel
      have hcheckTail : doConCheck env.c cn
          (t.length + right.length + (vc :: vs).length + 2) = true := by
        have heq : t.length + right.length + (vc :: vs).length + 2 =
            (h :: t).length + right.length + vs.length + 2 := by
          simp only [List.length_cons]
          omega
        rw [heq]
        exact hcheck
      have htail := ih h s2c sm vs_tail htail mid right cn (vc :: vs) hcheckTail
      have hfinal := Relation.ReflTransGen.trans hleft htail
      simpa [frame, List.reverse_cons, List.append_assoc] using hfinal

private theorem smallEvalList_capp_mid {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (left : List AstHOL.Exp) :
    ∀ (s sm : Store Value × HolFfiState σ) (vals : List Value),
      SmallEvalList env s (e :: left) (sm, .val vals) →
      ∀ (mid : AstHOL.Exp) (right : List AstHOL.Exp)
        (op : Op) (vs : List Value),
        Relation.ReflTransGen smallEStepReln
          (env, s, .exp e, [(.capp op vs () (left ++ mid :: right), env)])
          (env, sm, .exp mid,
            [(.capp op (vals.reverse ++ vs) () right, env)]) := by
  induction left generalizing e with
  | nil =>
      intro s sm vals hlist mid right op vs
      cases hlist
      rename_i vc vs_tail s2c env'c hstep htail
      cases htail
      let frame : SmallCtxt := (.capp op vs () (mid :: right), env)
      have hstepCtx := eStepAddCtxt s env (.exp e) [] sm env'c (.val vc)
        [] [frame] hstep
      have hstepRel : smallEStepReln (env'c, sm, .val vc, [frame])
          (env, sm, .exp mid, [(.capp op (vc :: vs) () right, env)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallPush, frame]
      have hleft := Relation.ReflTransGen.tail hstepCtx hstepRel
      simpa [frame, List.reverse_cons, List.reverse_nil, List.append_assoc]
        using hleft
  | cons h t ih =>
      intro s sm vals hlist mid right op vs
      cases hlist
      rename_i vc vs_tail s2c env'c hstep htail
      let frame : SmallCtxt :=
        (.capp op vs () (h :: (t ++ mid :: right)), env)
      have hstepCtx := eStepAddCtxt s env (.exp e) [] s2c env'c (.val vc)
        [] [frame] hstep
      have hstepRel : smallEStepReln (env'c, s2c, .val vc, [frame])
          (env, s2c, .exp h,
            [(.capp op (vc :: vs) () (t ++ mid :: right), env)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallPush, frame]
      have hleft := Relation.ReflTransGen.tail hstepCtx hstepRel
      have htail := ih h s2c sm vs_tail htail mid right op (vc :: vs)
      have hfinal := Relation.ReflTransGen.trans hleft htail
      simpa [frame, List.reverse_cons, List.append_assoc] using hfinal

/-- HOL `e_step_to_Con` (`smallStepPropsScript.sml:898`).
    Proof-length note: HOL's proof is 20 lines; this port is about 3x that with
    the private constructor middle-step helpers counted, because the list and
    context cases are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_to_Con" 898]
theorem eStepToCon {α : Type} :
    ∀ (left : List AstHOL.Exp) (mid : AstHOL.Exp)
      (right : List AstHOL.Exp) (env : SemEnv Value)
      (s : Store Value × HolFfiState α) (e : AstHOL.Exp)
      (sm : Store Value × HolFfiState α) (vals : List Value)
      (cn : Option (Ident ModN ConN)) (vs : List Value),
      SmallEvalList env s (e :: left) (sm, .val vals) ∧
        doConCheck env.c cn (left.length + right.length + vs.length + 2) = true →
      Relation.ReflTransGen smallEStepReln
        (env, s, .exp e,
          [(.ccon cn vs () (left ++ [mid] ++ right), env)])
        (env, sm, .exp mid,
          [(.ccon cn (vals.reverse ++ vs) () right, env)]) := by
  intro left mid right env s e sm vals cn vs h
  obtain ⟨hlist, hcheck⟩ := h
  have hmid := smallEvalList_ccon_mid env e left s sm vals hlist mid right cn vs
    (by simpa [List.append_assoc] using hcheck)
  simpa [List.append_assoc] using hmid

/-- HOL `e_step_to_App_mid` (`smallStepPropsScript.sml:929`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_to_App_mid" 929]
theorem eStepToAppMid {α : Type} :
    ∀ (left : List AstHOL.Exp) (mid : AstHOL.Exp)
      (right : List AstHOL.Exp) (env : SemEnv Value)
      (s : Store Value × HolFfiState α) (e : AstHOL.Exp)
      (sm : Store Value × HolFfiState α) (vals : List Value)
      (op : Op) (vs : List Value),
      SmallEvalList env s (e :: left) (sm, .val vals) →
      Relation.ReflTransGen smallEStepReln
        (env, s, .exp e,
          [(.capp op vs () (left ++ [mid] ++ right), env)])
        (env, sm, .exp mid,
          [(.capp op (vals.reverse ++ vs) () right, env)]) := by
  intro left mid right env s e sm vals op vs hlist
  have hmid := smallEvalList_capp_mid env e left s sm vals hlist mid right op vs
  simpa [List.append_assoc] using hmid

private theorem smallEvalList_append_split {σ : Type} (env : SemEnv Value)
    (left right : List AstHOL.Exp) :
    ∀ (s s' : Store Value × HolFfiState σ) (vs : List Value),
      SmallEvalList env s (left ++ right) (s', .val vs) →
      ∃ (lvs rvs : List Value) (sl : Store Value × HolFfiState σ),
        vs = lvs ++ rvs ∧
        SmallEvalList env s left (sl, .val lvs) ∧
        SmallEvalList env sl right (s', .val rvs) := by
  induction left with
  | nil =>
      intro s s' vs h
      simp only [List.nil_append] at h
      exact ⟨[], vs, s, rfl, SmallEvalList.nil env s, h⟩
  | cons e rest ih =>
      intro s s' vs h
      simp only [List.cons_append] at h
      cases h with
      | consVal hhead htail =>
          rename_i vc vsc s2c env'c
          rcases ih s2c s' vsc htail with ⟨lvs, rvs, sl, hvs, hleft, hright⟩
          refine ⟨vc :: lvs, rvs, sl, ?_, ?_, hright⟩
          · simp [hvs]
          · exact SmallEvalList.consVal hhead hleft

private theorem smallEvalList_append_of_split {σ : Type}
    (env : SemEnv Value) :
    ∀ (left : List AstHOL.Exp) (s : Store Value × HolFfiState σ)
      (lvs : List Value) (sl : Store Value × HolFfiState σ),
      SmallEvalList env s left (sl, .val lvs) →
      ∀ (right : List AstHOL.Exp) (rvs : List Value)
        (s' : Store Value × HolFfiState σ),
        SmallEvalList env sl right (s', .val rvs) →
        SmallEvalList env s (left ++ right) (s', .val (lvs ++ rvs)) := by
  intro left
  induction left with
  | nil =>
      intro s lvs sl hleft right rvs s' hright
      cases hleft
      simpa using hright
  | cons e rest ih =>
      intro s lvs sl hleft right rvs s' hright
      cases hleft with
      | consVal hhead htail =>
          rename_i vc vsc s2c env'c
          have htailApp := ih s2c vsc sl htail right rvs s' hright
          exact SmallEvalList.consVal hhead htailApp

/-- HOL `small_eval_list_Rval_APPEND`
    (`smallStepPropsScript.sml:958`).
    Proof-length note: HOL's proof is 16 lines; this port is about 2.2x that
    with the private list-append split helpers counted, because the split and
    reconstruction cases are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_list_Rval_APPEND" 958]
theorem smallEvalListRvalAppend {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (left right : List AstHOL.Exp)
      (s' : Store Value × HolFfiState α) (vs : List Value),
      SmallEvalList env s (left ++ right) (s', .val vs) ↔
        ∃ (lvs rvs : List Value) (sl : Store Value × HolFfiState α),
          vs = lvs ++ rvs ∧
          SmallEvalList env s left (sl, .val lvs) ∧
          SmallEvalList env sl right (s', .val rvs) := by
  intro env s left right s' vs
  constructor
  · intro h
    exact smallEvalList_append_split env left right s s' vs h
  · rintro ⟨lvs, rvs, sl, rfl, hleft, hright⟩
    exact smallEvalList_append_of_split env left s lvs sl hleft
      right rvs s' hright

private theorem smallEvalList_consVal_split {σ : Type}
    (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (e : AstHOL.Exp) (es : List AstHOL.Exp)
    (s' : Store Value × HolFfiState σ) (vals : List Value)
    (h : SmallEvalList env s (e :: es) (s', .val vals)) :
    ∃ (v : Value) (vs : List Value) (s2 : Store Value × HolFfiState σ)
      (env1 : SemEnv Value),
      vals = v :: vs ∧
      Relation.ReflTransGen smallEStepReln (env, s, .exp e, [])
        (env1, s2, .val v, []) ∧
      SmallEvalList env s2 es (s', .val vs) := by
  cases h with
  | consVal hstep hlist =>
      exact ⟨_, _, _, _, rfl, hstep, hlist⟩

private theorem smallEvalList_nil_inv {σ : Type} {env : SemEnv Value}
    {s s' : Store Value × HolFfiState σ} {vs : List Value}
    (h : SmallEvalList env s [] (s', .val vs)) : s' = s ∧ vs = [] := by
  cases h
  exact ⟨rfl, rfl⟩

/-- HOL `e_step_over_App_Opapp`
    (`smallStepPropsScript.sml:982-1023`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_over_App_Opapp" 982]
theorem eStepOverAppOpapp {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (e : AstHOL.Exp) (es : List AstHOL.Exp)
      (s' : Store Value × HolFfiState α) (vals : List Value)
      (vs : List Value) (env' : SemEnv Value) (ea : AstHOL.Exp),
      SmallEvalList env s (e :: es) (s', .val vals) ∧
        doOpApp (vals.reverse ++ vs) = some (env', ea) →
      Relation.ReflTransGen smallEStepReln
        (env, s, .exp e, [(.capp .opapp vs () es, env)])
        (env', s', .exp ea, []) := by
  intro env s e es s' vals vs env' ea h
  obtain ⟨hlist, hop⟩ := h
  obtain ⟨v, vs0, s2, env1, hvals, hstepE, htail⟩ :=
    smallEvalList_consVal_split env s e es s' vals hlist
  rcases listEndCase es with hnil | ⟨x, l', hes⟩
  · subst hnil
    obtain ⟨rfl, rfl⟩ := smallEvalList_nil_inv htail
    have hop' : doOpApp (v :: vs) = some (env', ea) := by
      rw [hvals] at hop
      simpa using hop
    let frame : SmallCtxt := (.capp .opapp vs () [], env)
    have hctx := eStepAddCtxt s env (.exp e) [] s' env1 (.val v) []
      [frame] hstepE
    have hfinal : smallEStepReln (env1, s', .val v, [frame])
        (env', s', .exp ea, []) := by
      simp [smallEStepReln, smallEStep, smallContinue, smallApplication,
        getOpClass, hop', frame]
    exact hctx.trans (Relation.ReflTransGen.single hfinal)
  · subst hes
    have hlist' : SmallEvalList env s ((e :: l') ++ [x]) (s', .val vals) :=
      hlist
    obtain ⟨lvs, rvs, sl, hvals, hleft, hright⟩ :=
      (smallEvalListRvalAppend env s (e :: l') [x] s' vals).mp hlist'
    obtain ⟨vx, rvs0, s2x, envx, hrvs, hstepX, hnilX⟩ :=
      smallEvalList_consVal_split env sl x [] s' rvs hright
    obtain ⟨rfl, rfl⟩ := smallEvalList_nil_inv hnilX
    have hop' : doOpApp (vx :: (lvs.reverse ++ vs)) = some (env', ea) := by
      have hrev : vals.reverse ++ vs = vx :: (lvs.reverse ++ vs) := by
        rw [hvals, hrvs]
        simp
      rwa [hrev] at hop
    have hmid := eStepToAppMid l' x [] env s e sl lvs .opapp vs hleft
    have hmid' : Relation.ReflTransGen smallEStepReln
        (env, s, .exp e, [(.capp .opapp vs () (l' ++ [x]), env)])
        (env, sl, .exp x,
          [(.capp .opapp (lvs.reverse ++ vs) () [], env)]) := by
      simpa only [List.append_nil] using hmid
    let frame : SmallCtxt := (.capp .opapp (lvs.reverse ++ vs) () [], env)
    have hctx := eStepAddCtxt sl env (.exp x) [] s' envx (.val vx) []
      [frame] hstepX
    have hfinal : smallEStepReln (envx, s', .val vx, [frame])
        (env', s', .exp ea, []) := by
      simp [smallEStepReln, smallEStep, smallContinue, smallApplication,
        getOpClass, hop', frame]
    exact hmid'.trans (hctx.trans (Relation.ReflTransGen.single hfinal))

/-- HOL `untyped_safety_exp_step`
    (`smallStepPropsScript.sml:1025-1033`).
    Proof-length note: HOL's proof is 4 lines; this port is about 37x that
    with the private `smallEStep_estuck_iff_step` helper and its
    `smallApplication_ne_estuck_step`, `smallContinue_eq_estuck_step`,
    `smallEStep_exp_ne_estuck_step` and `smallEStep_exn_eq_estuck_step`
    helpers counted (12 own lines), because Lean cases the expression
    prefix/step shapes explicitly instead of relying on `every_case_tac`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "untyped_safety_exp_step" 1025]
theorem untypedSafetyExpStep {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (e : ExpValExn) (c : List SmallCtxt),
      smallEStep (env, s, e, c) = .estuck ↔
        (∃ v : Value, e = .val v ∨ e = .exn v) ∧ c = [] := by
  intro env s e c
  constructor
  · intro h
    have h' := (smallEStep_estuck_iff_step env s e c).mp h
    rcases h' with ⟨v, hv, hc⟩ | ⟨v, hv, hc⟩
    · exact ⟨⟨v, Or.inl hv⟩, hc⟩
    · exact ⟨⟨v, Or.inr hv⟩, hc⟩
  · rintro ⟨⟨v, hv | hv⟩, hc⟩
    · exact (smallEStep_estuck_iff_step env s e c).mpr
        (Or.inl ⟨v, hv, hc⟩)
    · exact (smallEStep_estuck_iff_step env s e c).mpr
        (Or.inr ⟨v, hv, hc⟩)

/-- HOL `small_exp_safety1` (`smallStepPropsScript.sml:1035-1048`).
    Proof-length note: HOL's proof is 9 lines, and this port is about 3x that,
    because Lean cases the step result and safety side conditions explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_exp_safety1" 1035]
theorem smallExpSafety1 {α β : Type} :
    ∀ (s : Store Value × HolFfiState α) (env : SemEnv Value)
      (e : AstHOL.Exp) (_r : β),
      ¬ (smallEDiverges env s e ∧
        ∃ (r : (Store Value × HolFfiState α) × Result Value Value),
          smallEval env s e [] r) := by
  intro s env e _r h
  obtain ⟨hdiv, r, heval⟩ := h
  rcases r with ⟨s', res⟩
  cases res with
  | val v =>
      simp only [smallEval] at heval
      rcases heval with ⟨env', hrtc⟩
      rcases hdiv env' s' (.val v) [] hrtc with ⟨_e, _s, _x, _c, hstep⟩
      simp only [smallEStepReln, smallEStep, smallContinue] at hstep
      cases hstep
  | err err =>
      cases err with
      | raise v =>
          simp only [smallEval] at heval
          rcases heval with ⟨env', hrtc⟩
          rcases hdiv env' s' (.exn v) [] hrtc with ⟨_e, _s, _x, _c, hstep⟩
          simp only [smallEStepReln, smallEStep] at hstep
          cases hstep
      | abort a =>
          simp only [smallEval] at heval
          rcases heval with ⟨env', e', c', hrtc, habort⟩
          rcases hdiv env' s' e' c' hrtc with ⟨_e, _s, _x, _c, hstep⟩
          simp only [smallEStepReln] at hstep
          rw [hstep] at habort
          cases habort

/-- HOL `small_exp_safety2` (`smallStepPropsScript.sml:1050-1069`).
    Proof-length note: HOL's proof is 16 lines, and this port is about 2.2x that,
    because Lean carries the evaluation induction and abort/step split
    explicitly where HOL uses `every_case_tac` and `gvs`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_exp_safety2" 1050]
theorem smallExpSafety2 {α β γ : Type} :
    ∀ (_menv : α) (_cenv : β) (s : Store Value × HolFfiState γ)
      (env : SemEnv Value) (e : AstHOL.Exp),
      smallEDiverges env s e ∨
        ∃ r : (Store Value × HolFfiState γ) × Result Value Value,
          smallEval env s e [] r := by
  intro _menv _cenv s env e
  by_cases hno : ∃ r : (Store Value × HolFfiState γ) × Result Value Value,
      smallEval env s e [] r
  · exact Or.inr hno
  · left
    intro env' s' e' c' hrtc
    by_cases hnext : ∃ (env'' : SemEnv Value)
        (s'' : Store Value × HolFfiState γ) (e'' : ExpValExn)
        (c'' : List SmallCtxt),
        smallEStepReln (env', s', e', c') (env'', s'', e'', c'')
    · exact hnext
    · exfalso
      cases hstep : smallEStep (env', s', e', c') with
      | estep q =>
          rcases q with ⟨env'', s'', e'', c''⟩
          exact absurd ⟨env'', s'', e'', c'', hstep⟩ hnext
      | eabort a =>
          apply hno
          refine ⟨(s', .err (.abort a)), ?_⟩
          simp only [smallEval]
          exact ⟨env', e', c', hrtc, hstep⟩
      | estuck =>
          have hs := (untypedSafetyExpStep env' s' e' c').mp hstep
          rcases hs with ⟨⟨v, hv | hv⟩, hc⟩
          · rcases hv with rfl
            rcases hc with rfl
            apply hno
            refine ⟨(s', .val v), ?_⟩
            simp only [smallEval]
            exact ⟨env', hrtc⟩
          · cases hv
            cases hc
            apply hno
            refine ⟨(s', .err (.raise v)), ?_⟩
            simp only [smallEval]
            exact ⟨env', hrtc⟩

/-- HOL `untyped_safety_exp` (`smallStepPropsScript.sml:1071-1076`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "untyped_safety_exp" 1071]
theorem untypedSafetyExp {α : Type} :
    ∀ (s : Store Value × HolFfiState α) (env : SemEnv Value)
      (e : AstHOL.Exp),
      (∃ r : (Store Value × HolFfiState α) × Result Value Value,
        smallEval env s e [] r) ↔ ¬ smallEDiverges env s e := by
  intro s env e
  constructor
  · intro heval hdiv
    exact smallExpSafety1 s env e () ⟨hdiv, heval⟩
  · intro hndiv
    rcases smallExpSafety2 () () s env e with hdiv | heval
    · exact absurd hdiv hndiv
    · exact heval

/-- HOL `small_eval_decs_determ`
    (`smallStepPropsScript.sml:1095-1104`).
    Proof-length note: HOL's proof is 5 lines, and this port is about 6x that,
    because Lean inducts on the declaration list and cases each declaration
    result explicitly instead of using HOL's `metis_tac`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_determ" 1095]
theorem smallEvalDecsDeterm {α : Type} :
    ∀ (env : SemEnv Value) (st : State α) (ds : List Dec)
      (r1 r2 : State α × Result (SemEnv Value) Value),
      SmallEvalDecs env st ds r1 ∧ SmallEvalDecs env st ds r2 →
        r1 = r2 := by
  intro env st ds r1 r2 h
  obtain ⟨h1, h2⟩ := h
  revert r2
  induction h1 with
  | nil benv st =>
      intro r2 h2
      cases h2 with
      | nil => rfl
  | consVal hdec hrest ih =>
      intro r2 h2
      cases h2 with
      | consVal hdec2 hrest2 =>
          have hhead : (_, _) = (_, _) :=
            smallEvalDecDeterm _ _ _ _ ⟨hdec, hdec2⟩
          cases hhead
          have htail := ih _ hrest2
          injection htail with hst hres
          rw [hst, hres]
      | consErr hdec2 =>
          have hhead := smallEvalDecDeterm _ _ _ _ ⟨hdec, hdec2⟩
          cases hhead
  | consErr hdec =>
      intro r2 h2
      cases h2 with
      | consVal hdec2 hrest2 =>
          have hhead := smallEvalDecDeterm _ _ _ _ ⟨hdec, hdec2⟩
          cases hhead
      | consErr hdec2 =>
          exact smallEvalDecDeterm _ _ _ _ ⟨hdec, hdec2⟩

/-- HOL `small_decl_total` (`smallStepPropsScript.sml:1121-1150`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_decl_total" 1121]
theorem smallDeclTotal {α : Type} :
    ∀ (env : SemEnv Value) (a : SmallDeclState α),
      (∀ b : State α × Result (SemEnv Value) Value,
        ¬ smallEvalDec env a b) ↔
      smallDeclDiverges env a := by
  intro env a
  constructor
  · intro hno b hrtc
    rcases b with ⟨st, dev, dcs⟩
    cases hstep : smallDeclStep env (st, dev, dcs) with
    | dstep c => exact ⟨c, hstep⟩
    | dabort ab =>
        exfalso
        apply hno (st, .err (.abort ab))
        simp only [smallEvalDec]
        exact ⟨dev, dcs, hrtc, hstep⟩
    | ddone =>
        exfalso
        have hdd := (holDeclStepToDdone env st dev dcs).mp hstep
        rcases hdd with ⟨e, rfl, rfl⟩
        apply hno (st, .val e)
        simp only [smallEvalDec]
        exact hrtc
    | draise exn =>
        exfalso
        apply hno (st, .err (.raise exn))
        simp only [smallEvalDec]
        exact ⟨dev, dcs, hrtc, hstep⟩
  · intro hdiv b hev
    rcases b with ⟨st, res⟩
    cases res with
    | val e =>
        simp only [smallEvalDec] at hev
        rcases hdiv (st, .env e, []) hev with ⟨c, hc⟩
        simp only [smallDeclStepReln, smallDeclStep, smallDeclContinue] at hc
        cases hc
    | err err =>
        cases err with
        | raise v =>
            simp only [smallEvalDec] at hev
            rcases hev with ⟨dev', dcs', hrtc, hstep⟩
            rcases hdiv (st, dev', dcs') hrtc with ⟨c, hc⟩
            simp only [smallDeclStepReln] at hc
            rw [hstep] at hc
            cases hc
        | abort a0 =>
            simp only [smallEvalDec] at hev
            rcases hev with ⟨dev', dcs', hrtc, hstep⟩
            rcases hdiv (st, dev', dcs') hrtc with ⟨c, hc⟩
            simp only [smallDeclStepReln] at hc
            rw [hstep] at hc
            cases hc

private theorem extendDecEnv_empty_right_hol (env : SemEnv Value) :
    extendDecEnv env emptyDecEnv = env := by
  cases env with
  | mk v c =>
      cases v with
      | bind vv vm =>
          cases c with
          | bind cv cm =>
              simp [extendDecEnv, emptyDecEnv, nsAppend, nsEmpty]

private theorem extendDecEnv_empty_left_hol (env : SemEnv Value) :
    extendDecEnv emptyDecEnv env = env := by
  cases env with
  | mk v c =>
      cases v with
      | bind vv vm =>
          cases c with
          | bind cv cm =>
              simp [extendDecEnv, emptyDecEnv, nsAppend, nsEmpty]

/-- HOL `extend_dec_env_empty_dec_env`
    (`smallStepPropsScript.sml:1152-1157`).
    Proof-length note: HOL's proof is 1 line; this port is about 15x that with
    the private `extendDecEnv_empty_right_hol` and
    `extendDecEnv_empty_left_hol` helpers counted (1 own line), because Lean
    cases on the sem_env and namespace payloads explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "extend_dec_env_empty_dec_env" 1152]
theorem extendDecEnvEmptyDecEnv :
    (∀ env : SemEnv Value, extendDecEnv env emptyDecEnv = env) ∧
      (∀ env : SemEnv Value, extendDecEnv emptyDecEnv env = env) :=
  ⟨extendDecEnv_empty_right_hol, extendDecEnv_empty_left_hol⟩

/-- HOL `collapse_env_def` (`smallStepPropsScript.sml:1159-1169`).
    Proof-length note: HOL's proof is 1 line, and this port is about 11x that,
    because Lean splits the three continuation-frame constructors and list
    cases explicitly instead of HOL's one-line `srw_tac`/`simp`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "collapse_env_def" 1159]
theorem collapseEnvDef :
    (∀ benv : SemEnv Value, collapseEnv benv [] = benv) ∧
      (∀ (benv : SemEnv Value) (mn : ModN) (env : SemEnv Value)
        (ds : List Dec) (cs : DeclCtxt),
        collapseEnv benv (.cdmod mn env ds :: cs) =
          extendDecEnv env (collapseEnv benv cs)) ∧
      (∀ (benv lenv : SemEnv Value) (lds gds : List Dec) (cs : DeclCtxt),
        collapseEnv benv (.cdlocalL lenv lds gds :: cs) =
          extendDecEnv lenv (collapseEnv benv cs)) ∧
      ∀ (benv lenv genv : SemEnv Value) (gds : List Dec) (cs : DeclCtxt),
        collapseEnv benv (.cdlocalG lenv genv gds :: cs) =
          extendDecEnv (extendDecEnv genv lenv) (collapseEnv benv cs) := by
  constructor
  · intro benv
    rfl
  constructor
  · intro benv mn env ds cs
    rfl
  constructor
  · intro benv lenv lds gds cs
    rfl
  · intro benv lenv genv gds cs
    rfl

/-- HOL `collapse_env_APPEND`
    (`smallStepPropsScript.sml:1171-1177`).
    Proof-length note: HOL's proof is 1 line, and this port is about 17x that,
    because Lean inducts over the continuation list, cases all frame
    constructors, and rewrites with `extendDecEnv_assoc`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "collapse_env_APPEND" 1171]
theorem collapseEnvAppend :
    ∀ (c1 c2 : DeclCtxt) (benv : SemEnv Value),
      collapseEnv benv (c1 ++ c2) =
        collapseEnv (collapseEnv benv c2) c1 := by
  intro c1
  induction c1 with
  | nil =>
      intro c2 benv
      rfl
  | cons frame rest ih =>
      intro c2 benv
      cases frame with
      | cdmod mn env ds =>
          simp only [List.cons_append, collapseEnv]
          rw [ih]
      | cdlocalL lenv lds gds =>
          simp only [List.cons_append, collapseEnv]
          rw [ih]
      | cdlocalG lenv genv gds =>
          simp only [List.cons_append, collapseEnv]
          rw [ih]

/-- HOL `extend_collapse_env`
    (`smallStepPropsScript.sml:1179-1188`).
    Proof-length note: HOL's proof is 4 lines, and this port is about 6x that,
    because Lean unfolds the list induction and each frame case explicitly,
    preserving the associativity rewrites. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "extend_collapse_env" 1179]
theorem extendCollapseEnv :
    ∀ (c : DeclCtxt) (benv env : SemEnv Value),
      extendDecEnv (collapseEnv env c) benv =
        collapseEnv (extendDecEnv env benv) c := by
  intro c
  induction c with
  | nil =>
      intro benv env
      rfl
  | cons frame rest ih =>
      intro benv env
      cases frame with
      | cdmod mn env' ds =>
          simp only [collapseEnv]
          rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc env'
            (collapseEnv env rest) benv]
          rw [ih]
      | cdlocalL lenv lds gds =>
          simp only [collapseEnv]
          rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc lenv
            (collapseEnv env rest) benv]
          rw [ih]
      | cdlocalG lenv genv gds =>
          simp only [collapseEnv]
          rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
            (extendDecEnv genv lenv) (collapseEnv env rest) benv]
          rw [ih]

private theorem list_append_eq_right_empty {α : Type} {a b : List α}
    (h : a ++ b = b) : a = [] := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      have hlen := congrArg List.length h
      simp only [List.length_cons, List.length_append] at hlen
      omega

private theorem extendDecEnv_eq_iff_empty (x benv : SemEnv Value) :
    extendDecEnv x benv = benv ↔ x = emptyDecEnv := by
  constructor
  · intro h
    cases x with
    | mk xv xc =>
        cases benv with
        | mk bv bc =>
            cases xv with
            | bind xvv xvm =>
                cases xc with
                | bind xcv xcm =>
                    cases bv with
                    | bind bvv bvm =>
                        cases bc with
                        | bind bcv bcm =>
                            simp only [extendDecEnv] at h
                            injection h with hv hc
                            simp only [nsAppend] at hv hc
                            injection hv with hv1 hv2
                            injection hc with hc1 hc2
                            have e1 := list_append_eq_right_empty hv1
                            have e2 := list_append_eq_right_empty hv2
                            have e3 := list_append_eq_right_empty hc1
                            have e4 := list_append_eq_right_empty hc2
                            rw [e1, e2, e3, e4]
                            rfl
  · intro h
    cases h
    exact extendDecEnv_empty_left_hol benv

/-- HOL `collapse_env_unchanged`
    (`smallStepPropsScript.sml:1190-1202`).
    Proof-length note: HOL's proof is 9 lines; this port is about 5.4x that with
    the private `extendDecEnv` equality helpers counted, because the namespace
    append equality and empty-environment cases are expanded explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "collapse_env_unchanged" 1190]
theorem collapseEnvUnchanged :
    ∀ (c : DeclCtxt) (benv : SemEnv Value),
      collapseEnv benv c = benv ↔
        collapseEnv emptyDecEnv c = emptyDecEnv := by
  intro c benv
  have hsplit : collapseEnv benv c =
      extendDecEnv (collapseEnv emptyDecEnv c) benv := by
    have h := extendCollapseEnv c benv emptyDecEnv
    rw [extendDecEnvEmptyDecEnv.2 benv] at h
    exact h.symm
  rw [hsplit]
  exact extendDecEnv_eq_iff_empty _ benv

/-- HOL `collapse_env_split` (`smallStepPropsScript.sml:1204-1209`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "collapse_env_split" 1204]
theorem collapseEnvSplit :
    ∀ (benv : SemEnv Value) (env : DeclCtxt),
      collapseEnv benv env =
        extendDecEnv (collapseEnv emptyDecEnv env) benv := by
  intro benv env
  have h := extendCollapseEnv env benv emptyDecEnv
  rw [extendDecEnvEmptyDecEnv.2 benv] at h
  exact h.symm

/-- HOL `collapse_env_APPEND_alt`
    (`smallStepPropsScript.sml:1211-1217`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "collapse_env_APPEND_alt" 1211]
theorem collapseEnvAppendAlt :
    ∀ (c1 c2 : DeclCtxt) (benv : SemEnv Value),
      collapseEnv benv (c1 ++ c2) =
        extendDecEnv (collapseEnv emptyDecEnv c1) (collapseEnv benv c2) := by
  intro c1 c2 benv
  rw [collapseEnvAppend]
  rw [collapseEnvSplit]

/-- HOL `small_eval_dec_prefix`
    (`smallStepPropsScript.sml:1219-1230`).
    Proof-length note: HOL's proof is 5 lines, and this port is about 3x that,
    because Lean inducts over `SmallEvalDecs` and composes the closure with
    `collapseEnvSplit` explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_dec_prefix" 1219]
theorem smallEvalDecPrefix {α : Type} :
    ∀ (benv : SemEnv Value) (dst dst' : SmallDeclState α)
      (res : State α × Result (SemEnv Value) Value),
      Relation.ReflTransGen (smallDeclStepReln benv) dst dst' →
      smallEvalDec benv dst' res → smallEvalDec benv dst res := by
  intro benv dst dst' res hrtc h
  rcases res with ⟨st, res⟩
  cases res with
  | val e =>
      simp only [smallEvalDec] at h ⊢
      exact hrtc.trans h
  | err err =>
      cases err with
      | raise v =>
          simp only [smallEvalDec] at h ⊢
          rcases h with ⟨dev', dcs', h', hstep⟩
          exact ⟨dev', dcs', hrtc.trans h', hstep⟩
      | abort a =>
          simp only [smallEvalDec] at h ⊢
          rcases h with ⟨dev', dcs', h', hstep⟩
          exact ⟨dev', dcs', hrtc.trans h', hstep⟩

private def appendCtxtResult {α : Type} (extra : DeclCtxt) :
    DeclStepResult α → DeclStepResult α
  | .dstep (st, dev, c) => .dstep (st, dev, c ++ extra)
  | .dabort a => .dabort a
  | .ddone => .ddone
  | .draise v => .draise v

private theorem smallDeclContinue_append {α : Type} (env : SemEnv Value)
    (st : State α) (c extra : DeclCtxt) (r : DeclStepResult α)
    (h : smallDeclContinue env st c = r) (hne : r ≠ .ddone) :
    smallDeclContinue env st (c ++ extra) = appendCtxtResult extra r := by
  subst r
  cases c with
  | nil =>
      simp [smallDeclContinue] at hne
  | cons frame rest =>
      cases frame with
      | cdmod mn env0 ds =>
          cases ds with
          | nil =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
          | cons d ds =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
      | cdlocalL lenv lds gds =>
          cases lds with
          | nil =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
          | cons ld lds =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
      | cdlocalG lenv genv gds =>
          cases gds with
          | nil =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
          | cons gd gds =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]

private theorem smallDeclContinue_cons_ne_ddone {α : Type}
    (env : SemEnv Value) (st : State α) (frame : DeclCtxtFrame)
    (rest : DeclCtxt) :
    smallDeclContinue env st (frame :: rest) ≠ .ddone := by
  cases frame with
  | cdmod mn env0 ds =>
      cases ds with
      | nil => simp [smallDeclContinue]
      | cons d ds => simp [smallDeclContinue]
  | cdlocalL lenv lds gds =>
      cases lds with
      | nil => simp [smallDeclContinue]
      | cons ld lds => simp [smallDeclContinue]
  | cdlocalG lenv genv gds =>
      cases gds with
      | nil => simp [smallDeclContinue]
      | cons gd gds => simp [smallDeclContinue]

private theorem smallDeclStep_ctxtWeaken {α : Type} (benv : SemEnv Value)
    (extra : DeclCtxt) (st : State α) (dev : DeclEval) (c : DeclCtxt)
    (hnb : ¬ (c = [] ∧ ∃ e, dev = .env e)) :
    smallDeclStep benv (st, dev, c ++ extra) =
      appendCtxtResult extra
        (smallDeclStep (collapseEnv benv extra) (st, dev, c)) := by
  have hcol : collapseEnv benv (c ++ extra) =
      collapseEnv (collapseEnv benv extra) c := collapseEnvAppend c extra benv
  cases dev with
  | decl d =>
      cases d with
      | dlet locs p e =>
          simp only [smallDeclStep, hcol]
          by_cases hc : (patBindings p).Nodup ∧
              everyExp (oneConCheck (collapseEnv (collapseEnv benv extra) c).c) e
          · simp [hc, appendCtxtResult]
          · simp [hc, appendCtxtResult]
      | dletrec locs funs =>
          simp only [smallDeclStep, hcol]
          by_cases hc : (funs.map Prod.fst).Nodup ∧
              funs.all (fun x => everyExp
                (oneConCheck (collapseEnv (collapseEnv benv extra) c).c) x.2.snd)
          · simp [hc, appendCtxtResult]
          · simp only [ite_eq_right hc, appendCtxtResult]
      | dtype locs tds =>
          simp only [smallDeclStep]
          by_cases hc : tds.all checkDupCtors
          · simp [hc, appendCtxtResult]
          · simp [hc, appendCtxtResult]
      | dtabbrev locs tvs n t =>
          simp [smallDeclStep, appendCtxtResult]
      | dexn locs cn ts =>
          simp [smallDeclStep, appendCtxtResult]
      | dmod mn ds =>
          simp [smallDeclStep, appendCtxtResult, List.cons_append]
      | dlocal lds gds =>
          simp [smallDeclStep, appendCtxtResult, List.cons_append]
      | denv n =>
          simp only [smallDeclStep, hcol]
          cases h : declareEnv st.evalState
              (collapseEnv (collapseEnv benv extra) c) with
          | none =>
              simp [appendCtxtResult]
          | some res =>
              rcases res with ⟨x, es'⟩
              simp [appendCtxtResult]
  | env env0 =>
      simp only [smallDeclStep] at ⊢
      cases c with
      | nil => exact (hnb ⟨rfl, ⟨env0, rfl⟩⟩).elim
      | cons frame rest =>
          exact smallDeclContinue_append env0 st (frame :: rest) extra
            (smallDeclContinue env0 st (frame :: rest)) rfl
            (smallDeclContinue_cons_ne_ddone env0 st frame rest)
  | expVal env0 ev ec locs p =>
      cases ev with
      | exp e =>
          cases ec with
          | nil =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .exp e, []) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs, appendCtxtResult]
              | eabort a =>
                  simp [smallDeclStep, hs, appendCtxtResult]
              | estuck =>
                  simp [smallDeclStep, hs, appendCtxtResult]
          | cons frame rest =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .exp e, frame :: rest) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs, appendCtxtResult]
              | eabort a =>
                  simp [smallDeclStep, hs, appendCtxtResult]
              | estuck =>
                  simp [smallDeclStep, hs, appendCtxtResult]
      | val v =>
          cases ec with
          | nil =>
              by_cases hb : (patBindings p).Nodup
              · cases hp : pmatch (collapseEnv (collapseEnv benv extra) c).c
                    st.refs p v [] with
                | typeError =>
                    simp [smallDeclStep, hcol, hb, hp, appendCtxtResult]
                | noMatch =>
                    simp [smallDeclStep, hcol, hb, hp, appendCtxtResult]
                | «match» newVals =>
                    simp [smallDeclStep, hcol, hb, hp, appendCtxtResult]
              · simp [smallDeclStep, hb, appendCtxtResult]
          | cons frame rest =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .val v, frame :: rest) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs, appendCtxtResult]
              | eabort a =>
                  simp [smallDeclStep, hs, appendCtxtResult]
              | estuck =>
                  simp [smallDeclStep, hs, appendCtxtResult]
      | exn v =>
          cases ec with
          | nil =>
              simp [smallDeclStep, appendCtxtResult]
          | cons frame rest =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .exn v, frame :: rest) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs, appendCtxtResult]
              | eabort a =>
                  simp [smallDeclStep, hs, appendCtxtResult]
              | estuck =>
                  simp [smallDeclStep, hs, appendCtxtResult]

private theorem smallDeclStepReln_ctxtWeaken {α : Type}
    (benv : SemEnv Value) (extra : DeclCtxt)
    (a b : SmallDeclState α)
    (h : smallDeclStepReln (collapseEnv benv extra) a b) :
    smallDeclStepReln benv
      (a.1, a.2.1, a.2.2 ++ extra)
      (b.1, b.2.1, b.2.2 ++ extra) := by
  rcases a with ⟨st, dev, c⟩
  rcases b with ⟨st', dev', c'⟩
  have hstep : smallDeclStep (collapseEnv benv extra) (st, dev, c) =
      .dstep (st', dev', c') := h
  have hnb : ¬ (c = [] ∧ ∃ e, dev = .env e) := by
    rintro ⟨rfl, ⟨e, rfl⟩⟩
    simp [smallDeclStep, smallDeclContinue] at hstep
  have hw := smallDeclStep_ctxtWeaken benv extra st dev c hnb
  rw [hstep, appendCtxtResult] at hw
  exact hw

/-- HOL `decl_step_ctxt_weaken_Dstep`
    (`smallStepPropsScript.sml:1232-1243`).
    Proof-length note: HOL's proof is 6 lines; this port is about 26x that with
    the private `smallDeclStep_ctxtWeaken` case analysis helper counted,
    because every declaration, expression and context shape is split. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_ctxt_weaken_Dstep" 1232]
theorem declStepCtxtWeakenDstep {σ : Type} :
    ∀ (benv : SemEnv Value) (extra : DeclCtxt) (st : State σ)
      (dev : DeclEval) (c : DeclCtxt) (s' : State σ) (dev' : DeclEval)
      (c' : DeclCtxt),
      smallDeclStep (collapseEnv benv extra) (st, dev, c) =
          .dstep (s', dev', c') →
        smallDeclStep benv (st, dev, c ++ extra) =
          .dstep (s', dev', c' ++ extra) := by
  intro benv extra st dev c s' dev' c' h
  have hnb : ¬ (c = [] ∧ ∃ e, dev = .env e) := by
    rintro ⟨rfl, ⟨e, rfl⟩⟩
    simp [smallDeclStep, smallDeclContinue] at h
  have hw := smallDeclStep_ctxtWeaken benv extra st dev c hnb
  rw [h, appendCtxtResult] at hw
  exact hw

/-- HOL `decl_step_ctxt_weaken_Dabort`
    (`smallStepPropsScript.sml:1245-1256`).
    Proof-length note: HOL's proof is 6 lines; this port is about 26x that with
    the private `smallDeclStep_ctxtWeaken` case analysis helper counted,
    because every declaration, expression and context shape is split. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_ctxt_weaken_Dabort" 1245]
theorem declStepCtxtWeakenDabort {σ α β γ : Type} :
    ∀ (benv : SemEnv Value) (extra : DeclCtxt) (st : State σ)
      (dev : DeclEval) (c : DeclCtxt) (_s' : α) (_dev' : β) (_c' : γ)
      (a : Abort),
      smallDeclStep (collapseEnv benv extra) (st, dev, c) = .dabort a →
        smallDeclStep benv (st, dev, c ++ extra) = .dabort a := by
  intro benv extra st dev c _s' _dev' _c' a h
  have hnb : ¬ (c = [] ∧ ∃ e, dev = .env e) := by
    rintro ⟨rfl, ⟨e, rfl⟩⟩
    simp [smallDeclStep, smallDeclContinue] at h
  have hw := smallDeclStep_ctxtWeaken benv extra st dev c hnb
  rw [h, appendCtxtResult] at hw
  exact hw

/-- HOL `decl_step_ctxt_weaken_Draise`
    (`smallStepPropsScript.sml:1258-1269`).
    Proof-length note: HOL's proof is 6 lines; this port is about 26x that with
    the private `smallDeclStep_ctxtWeaken` case analysis helper counted,
    because every declaration, expression and context shape is split. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_ctxt_weaken_Draise" 1258]
theorem declStepCtxtWeakenDraise {σ α β γ : Type} :
    ∀ (benv : SemEnv Value) (extra : DeclCtxt) (st : State σ)
      (dev : DeclEval) (c : DeclCtxt) (_s' : α) (_dev' : β) (_c' : γ)
      (a : Value),
      smallDeclStep (collapseEnv benv extra) (st, dev, c) = .draise a →
        smallDeclStep benv (st, dev, c ++ extra) = .draise a := by
  intro benv extra st dev c _s' _dev' _c' a h
  have hnb : ¬ (c = [] ∧ ∃ e, dev = .env e) := by
    rintro ⟨rfl, ⟨e, rfl⟩⟩
    simp [smallDeclStep, smallDeclContinue] at h
  have hw := smallDeclStep_ctxtWeaken benv extra st dev c hnb
  rw [h, appendCtxtResult] at hw
  exact hw

/-- HOL `decl_step_ctxt_weaken_err`
    (`smallStepPropsScript.sml:1271-1278`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_ctxt_weaken_err" 1271]
theorem declStepCtxtWeakenErr {σ α β γ : Type} :
    ∀ (benv : SemEnv Value) (extra : DeclCtxt) (st : State σ)
      (dev : DeclEval) (c : DeclCtxt) (_s' : α) (_dev' : β) (_c' : γ)
      (a : ErrorResult Value),
      smallDeclStep (collapseEnv benv extra) (st, dev, c) =
          rerrToDeclStepResult a →
        smallDeclStep benv (st, dev, c ++ extra) =
          rerrToDeclStepResult a := by
  intro benv extra st dev c _s' _dev' _c' a h
  cases a with
  | raise v =>
      simp only [rerrToDeclStepResult] at h ⊢
      exact declStepCtxtWeakenDraise benv extra st dev c _s' _dev' _c' v h
  | abort ab =>
      simp only [rerrToDeclStepResult] at h ⊢
      exact declStepCtxtWeakenDabort benv extra st dev c _s' _dev' _c' ab h

/-- HOL `RTC_decl_step_reln_ctxt_weaken`
    (`smallStepPropsScript.sml:1280-1290`).
    Proof-length note: HOL's proof is 5 lines; this port is about 34.4x that
    with the private `smallDeclStep_ctxtWeaken` (shared with the
    declaration-context weakening theorems), `smallDeclContinue_append`,
    `smallDeclContinue_cons_ne_ddone` and `smallDeclStepReln_ctxtWeaken`
    helpers counted (12 own lines), because Lean inducts over the closure with
    mapped endpoint tuples and applies the declaration-context weakening step
    explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "RTC_decl_step_reln_ctxt_weaken" 1280]
theorem rtcDeclStepRelnCtxtWeaken {σ : Type} :
    ∀ (benv : SemEnv Value) (extra : DeclCtxt) (st : State σ)
      (dev : DeclEval) (c : DeclCtxt) (s' : State σ) (dev' : DeclEval)
      (c' : DeclCtxt),
      Relation.ReflTransGen (smallDeclStepReln (collapseEnv benv extra))
          (st, dev, c) (s', dev', c') →
        Relation.ReflTransGen (smallDeclStepReln benv)
          (st, dev, c ++ extra) (s', dev', c' ++ extra) := by
  intro benv extra st dev c s' dev' c' h
  have hmap : ∀ (a b : SmallDeclState σ),
      Relation.ReflTransGen (smallDeclStepReln (collapseEnv benv extra)) a b →
      Relation.ReflTransGen (smallDeclStepReln benv)
        (a.1, a.2.1, a.2.2 ++ extra) (b.1, b.2.1, b.2.2 ++ extra) := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        exact Relation.ReflTransGen.tail ih
          (smallDeclStepReln_ctxtWeaken benv extra _ _ hstep)
  simpa using hmap (st, dev, c) (s', dev', c') h

/-- HOL `decl_step_to_Draise`
    (`smallStepPropsScript.sml:1292-1306`). The HOL existential witness
    `env'' : α` in the exception case is unused and has an unconstrained
    independent type, so it is omitted as vacuous, as in
    `smallEvalListAppError`.
    Proof-length note: HOL's proof is 3 lines, and this port is about 12x that,
    because Lean needs explicit declaration, expression, continuation, and
    pmatch case splits where HOL uses `gvs` and repeated `every_case_tac`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_to_Draise" 1292]
theorem declStepToDraise {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (dev : DeclEval) (c : DeclCtxt)
      (ex : Value),
      smallDeclStep env (st, dev, c) = .draise ex ↔
        (∃ (env' : SemEnv Value) (v : Value) (locs : Locs) (p : Pat),
            dev = .expVal env' (.val v) [] locs p ∧
            (patBindings p).Nodup ∧
            pmatch (collapseEnv env c).c st.refs p v [] = .noMatch ∧
            ex = bindExnV) ∨
          ∃ (env' : SemEnv Value) (v : Value) (locs : Locs) (p : Pat),
            dev = .expVal env' (.exn v) [] locs p ∧ ex = v := by
  intro benv st dev c ex
  constructor
  · intro h
    simp only [smallDeclStep] at h
    case_eqs at h
    · cases c with
      | nil => simp [smallDeclContinue] at h
      | cons frame rest =>
          cases frame with
          | cdmod mn e ds =>
              cases ds with
              | nil => simp [smallDeclContinue] at h
              | cons d ds => simp [smallDeclContinue] at h
          | cdlocalL lenv lds gds =>
              cases lds with
              | nil => simp [smallDeclContinue] at h
              | cons ld lds => simp [smallDeclContinue] at h
          | cdlocalG lenv genv gds =>
              cases gds with
              | nil => simp [smallDeclContinue] at h
              | cons gd gds => simp [smallDeclContinue] at h
    · rename_i dev env locs p ev ec v hnd x heq
      exact Or.inl ⟨env, v, locs, p, rfl, hnd, heq, rfl⟩
    · rename_i dev env locs p ev ec v
      exact Or.inr ⟨env, v, locs, p, rfl, rfl⟩
  · intro h
    rcases h with
      ⟨env', v, locs, p, hdev, hnd, hpmatch, hex⟩ |
      ⟨env', v, locs, p, hdev, hex⟩
    · subst hdev
      subst hex
      simp only [smallDeclStep, hnd, ite_true, hpmatch]
    · subst hdev
      subst hex
      simp [smallDeclStep]

private theorem smallEStepReln_declStepReln {σ : Type}
    (env : SemEnv Value) (stffi : Store Value × HolFfiState σ)
    (ev : ExpValExn) (cs : List SmallCtxt) (env' : SemEnv Value)
    (stffi' : Store Value × HolFfiState σ) (ev' : ExpValExn)
    (cs' : List SmallCtxt) (benv : SemEnv Value) (st : State σ)
    (locs : Locs) (p : Pat) (dcs : DeclCtxt)
    (h : smallEStepReln (env, stffi, ev, cs) (env', stffi', ev', cs')) :
    smallDeclStepReln benv
      ({ st with refs := stffi.1, ffi := stffi.2 },
        .expVal env ev cs locs p, dcs)
      ({ st with refs := stffi'.1, ffi := stffi'.2 },
        .expVal env' ev' cs' locs p, dcs) := by
  rcases stffi with ⟨refs, ffi⟩
  rcases stffi' with ⟨refs', ffi'⟩
  have hstep : smallEStep (env, (refs, ffi), ev, cs) =
      .estep (env', (refs', ffi'), ev', cs') := h
  cases ev with
  | val v =>
      cases cs with
      | nil =>
          simp [smallEStep, smallContinue] at hstep
      | cons frame rest =>
          simp [smallDeclStepReln, smallDeclStep, hstep]
  | exn v =>
      cases cs with
      | nil =>
          simp [smallEStep] at hstep
      | cons frame rest =>
          simp [smallDeclStepReln, smallDeclStep, hstep]
  | exp e =>
      cases cs with
      | nil =>
          simp [smallDeclStepReln, smallDeclStep, hstep]
      | cons frame rest =>
          simp [smallDeclStepReln, smallDeclStep, hstep]

private theorem smallEStepReln_rtc_declStepReln {σ : Type}
    (benv : SemEnv Value) (st : State σ) (locs : Locs) (p : Pat)
    (dcs : DeclCtxt) :
    ∀ (a b : SmallStepState σ),
      Relation.ReflTransGen smallEStepReln a b →
      ∀ (env : SemEnv Value) (stffi : Store Value × HolFfiState σ)
        (ev : ExpValExn) (cs : List SmallCtxt) (env' : SemEnv Value)
        (stffi' : Store Value × HolFfiState σ) (ev' : ExpValExn)
        (cs' : List SmallCtxt),
        a = (env, stffi, ev, cs) → b = (env', stffi', ev', cs') →
        Relation.ReflTransGen (smallDeclStepReln benv)
          ({ st with refs := stffi.1, ffi := stffi.2 },
            .expVal env ev cs locs p, dcs)
          ({ st with refs := stffi'.1, ffi := stffi'.2 },
            .expVal env' ev' cs' locs p, dcs) := by
  intro a b h
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl =>
      intro env stffi ev cs env' stffi' ev' cs' ha hb
      subst ha
      cases hb
      exact Relation.ReflTransGen.refl
  | single hstep =>
      intro env stffi ev cs env' stffi' ev' cs' ha hb
      subst ha
      cases hb
      exact Relation.ReflTransGen.single
        (smallEStepReln_declStepReln env stffi ev cs env' stffi' ev' cs'
          benv st locs p dcs hstep)
  | trans h1 h2 ih1 ih2 =>
      rename_i _a mid _c
      intro env stffi ev cs env' stffi' ev' cs' ha hb
      rcases mid with ⟨envm, stffim, evm, csm⟩
      have h1' := ih1 env stffi ev cs envm stffim evm csm ha rfl
      have h2' := ih2 envm stffim evm csm env' stffi' ev' cs' rfl hb
      exact Relation.ReflTransGen.trans h1' h2'

/-- HOL `e_step_reln_decl_step_reln`
    (`smallStepPropsScript.sml:1308-1324`).
    Proof-length note: HOL's proof is 6 lines; this port is about 8x that with
    the private step-mapping and closure-transport helpers counted, because
    each single-step and induction case is written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "e_step_reln_decl_step_reln" 1308]
theorem eStepRelnDeclStepReln {σ : Type} :
    ∀ (env : SemEnv Value) (stffi : Store Value × HolFfiState σ)
      (ev : ExpValExn) (cs : List SmallCtxt) (env' : SemEnv Value)
      (stffi' : Store Value × HolFfiState σ) (ev' : ExpValExn)
      (cs' : List SmallCtxt) (benv : SemEnv Value) (st : State σ)
      (locs : Locs) (p : Pat) (dcs : DeclCtxt),
      Relation.ReflTransGen smallEStepReln (env, stffi, ev, cs)
          (env', stffi', ev', cs') →
        Relation.ReflTransGen (smallDeclStepReln benv)
          ({ st with refs := stffi.1, ffi := stffi.2 },
            .expVal env ev cs locs p, dcs)
          ({ st with refs := stffi'.1, ffi := stffi'.2 },
            .expVal env' ev' cs' locs p, dcs) := by
  intro env stffi ev cs env' stffi' ev' cs' benv st locs p dcs h
  exact smallEStepReln_rtc_declStepReln benv st locs p dcs
    (env, stffi, ev, cs) (env', stffi', ev', cs') h
    env stffi ev cs env' stffi' ev' cs' rfl rfl

private theorem extendDecEnv_assoc_hol (inner middle outer : SemEnv Value) :
    extendDecEnv inner (extendDecEnv middle outer) =
      extendDecEnv (extendDecEnv inner middle) outer :=
  Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc inner middle outer

private theorem smallEvalDec_ctxtWeaken {σ : Type}
    (benv enva : SemEnv Value) (st0 : State σ) (d : Dec)
    (st1 : State σ) (res : Result (SemEnv Value) Value) (extra : DeclCtxt)
    (hdec : smallEvalDec benv (st0, .decl d, []) (st1, res))
    (hcol : collapseEnv enva extra = benv) :
    match res with
    | .val env1 =>
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st0, .decl d, extra) (st1, .env env1, extra)
    | .err err =>
        ∃ dst : DeclEval × DeclCtxt,
          Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra) (st1, dst.1, dst.2) ∧
          smallDeclStep enva (st1, dst.1, dst.2) =
            rerrToDeclStepResult err := by
  cases res with
  | val env1 =>
      simp only [smallEvalDec] at hdec
      have h0 : Relation.ReflTransGen
          (smallDeclStepReln (collapseEnv enva extra))
          (st0, .decl d, []) (st1, .env env1, []) := by
        simpa only [hcol] using hdec
      simpa using rtcDeclStepRelnCtxtWeaken enva extra
        st0 (.decl d) [] st1 (.env env1) [] h0
  | err err =>
      cases err with
      | raise v =>
          simp only [smallEvalDec] at hdec
          rcases hdec with ⟨dev', dcs', hrtc, hstep⟩
          have h0 : Relation.ReflTransGen
              (smallDeclStepReln (collapseEnv enva extra))
              (st0, .decl d, []) (st1, dev', dcs') := by
            simpa only [hcol] using hrtc
          have hrtcW : Relation.ReflTransGen (smallDeclStepReln enva)
              (st0, .decl d, extra) (st1, dev', dcs' ++ extra) := by
            simpa using rtcDeclStepRelnCtxtWeaken enva extra
              st0 (.decl d) [] st1 dev' dcs' h0
          have hstep' : smallDeclStep (collapseEnv enva extra)
              (st1, dev', dcs') = .draise v := by
            simpa only [hcol] using hstep
          have hstepW := declStepCtxtWeakenDraise enva extra
            st1 dev' dcs' () () () v hstep'
          refine ⟨(dev', dcs' ++ extra), hrtcW, ?_⟩
          simpa [rerrToDeclStepResult] using hstepW
      | abort a =>
          simp only [smallEvalDec] at hdec
          rcases hdec with ⟨dev', dcs', hrtc, hstep⟩
          have h0 : Relation.ReflTransGen
              (smallDeclStepReln (collapseEnv enva extra))
              (st0, .decl d, []) (st1, dev', dcs') := by
            simpa only [hcol] using hrtc
          have hrtcW : Relation.ReflTransGen (smallDeclStepReln enva)
              (st0, .decl d, extra) (st1, dev', dcs' ++ extra) := by
            simpa using rtcDeclStepRelnCtxtWeaken enva extra
              st0 (.decl d) [] st1 dev' dcs' h0
          have hstep' : smallDeclStep (collapseEnv enva extra)
              (st1, dev', dcs') = .dabort a := by
            simpa only [hcol] using hstep
          have hstepW := declStepCtxtWeakenDabort enva extra
            st1 dev' dcs' () () () a hstep'
          refine ⟨(dev', dcs' ++ extra), hrtcW, ?_⟩
          simpa [rerrToDeclStepResult] using hstepW

private theorem smallEvalDecsRvalDmodAux {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      SmallEvalDecs env st decs res →
      ∀ (st' : State σ) (new_env : SemEnv Value)
        (envc envb enva : SemEnv Value) (mn : ModN),
        res = (st', .val new_env) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdmod mn envb decs])
          (st', .env (liftDecEnv mn
            (extendDecEnv (extendDecEnv new_env envc) envb)), []) := by
  intro env st decs res hdecs
  refine SmallEvalDecs.rec (σ := σ)
    (motive := fun env st decs res _ =>
      ∀ (st' : State σ) (new_env : SemEnv Value)
        (envc envb enva : SemEnv Value) (mn : ModN),
        res = (st', .val new_env) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdmod mn envb decs])
          (st', .env (liftDecEnv mn
            (extendDecEnv (extendDecEnv new_env envc) envb)), []))
    ?_ ?_ ?_ hdecs
  · intro benv st0 st' new_env envc envb enva mn hres henv
    injection hres with hst hres2
    injection hres2 with hnew
    rw [← hst, ← hnew]
    have hstep : smallDeclStepReln enva
        (st0, .env envc, [.cdmod mn envb []])
        (st0, .env (liftDecEnv mn (extendDecEnv envc envb)), []) := by
      simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
    simpa [extendDecEnv_empty_left_hol] using
      Relation.ReflTransGen.single hstep
  · intro benv d ds env1 rTail st0 st1 st2 hdec hrest ih
      st' new_env envc envb enva mn hres henv
    cases rTail with
    | val tailEnv =>
        simp only [combineDecResult] at hres
        injection hres with hst hres2
        injection hres2 with hnew
        rw [← hst, ← hnew]
        let extra : DeclCtxt :=
          [.cdmod mn (extendDecEnv envc envb) ds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        have hdecWeaken : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra)
            (st1, .env env1, extra) := by
          have hw := smallEvalDec_ctxtWeaken benv enva st0 d st1 (.val env1)
            extra hdec (hcol.trans henv.symm)
          simpa only using hw
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdmod mn envb (d :: ds)])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        have hprefix := Relation.ReflTransGen.head hstep0 hdecWeaken
        have henvTail : extendDecEnv env1 benv =
            extendDecEnv (extendDecEnv env1 (extendDecEnv envc envb))
              enva := by
          rw [henv]
          exact extendDecEnv_assoc_hol env1 (extendDecEnv envc envb) enva
        have hih := ih st2 tailEnv env1 (extendDecEnv envc envb) enva mn
          rfl henvTail
        have hih' : Relation.ReflTransGen (smallDeclStepReln enva)
            (st1, .env env1, [.cdmod mn (extendDecEnv envc envb) ds])
            (st2, .env (liftDecEnv mn
              (extendDecEnv (extendDecEnv (extendDecEnv tailEnv env1) envc)
                envb)), []) := by
          simpa only [extendDecEnv_assoc_hol] using hih
        exact hprefix.trans hih'
    | err e =>
        simp only [combineDecResult] at hres
        injection hres with _ hres2
        cases hres2
  · intro benv d ds e st0 st1 hdec
      st' new_env envc envb enva mn hres henv
    injection hres with _ hres2
    cases hres2

/-- HOL `small_eval_decs_Rval_Dmod_lemma`
    (`smallStepPropsScript.sml:1326-1344`).
    Proof-length note: HOL's proof is 11 lines; this port is about 11x that,
    counting the wrapper, Aux and shared `smallEvalDec_ctxtWeaken` helper
    (47 lines), because the induction records every declaration-context
    weakening and association rewrite explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rval_Dmod_lemma" 1326]
theorem smallEvalDecsRvalDmodLemma {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (st' : State σ) (new_env : SemEnv Value)
      (envc envb enva : SemEnv Value) (mn : ModN),
      SmallEvalDecs env st decs (st', .val new_env) ∧
        env = extendDecEnv (extendDecEnv envc envb) enva →
      Relation.ReflTransGen (smallDeclStepReln enva)
        (st, .env envc, [.cdmod mn envb decs])
        (st', .env (liftDecEnv mn
          (extendDecEnv (extendDecEnv new_env envc) envb)), []) := by
  intro env st decs st' new_env envc envb enva mn h
  obtain ⟨hdecs, henv⟩ := h
  exact smallEvalDecsRvalDmodAux env st decs (st', .val new_env) hdecs
    st' new_env envc envb enva mn rfl henv

/-- HOL `small_eval_decs_Rval_Dmod`
    (`smallStepPropsScript.sml:1346-1355`).
    Proof-length note: HOL's proof is 3 lines; this port is about 10x that
    with the shared private `extendDecEnv_empty_right_hol` and
    `extendDecEnv_empty_left_hol` helpers counted (16 own lines), because
    Lean routes through the private Aux induction with explicit result-pair
    cases and `extendDecEnv` association rewrites. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rval_Dmod" 1346]
theorem smallEvalDecsRvalDmod {α β : Type} :
    ∀ (env : SemEnv Value) (st : State α) (ds : List Dec) (_res : β)
      (st' : State α) (new_env : SemEnv Value) (mn : ModN),
      SmallEvalDecs env st ds (st', .val new_env) →
        smallEvalDec env (st, .decl (.dmod mn ds), [])
          (st', .val (liftDecEnv mn new_env)) := by
  intro env st ds _res st' new_env mn h
  have henv : env =
      extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv) env := by
    simp [extendDecEnv_empty_left_hol]
  have hrtc := smallEvalDecsRvalDmodLemma env st ds st' new_env
    emptyDecEnv emptyDecEnv env mn ⟨h, henv⟩
  have hrtc' : Relation.ReflTransGen (smallDeclStepReln env)
      (st, .env emptyDecEnv, [.cdmod mn emptyDecEnv ds])
      (st', .env (liftDecEnv mn new_env), []) := by
    simpa [extendDecEnv_empty_right_hol] using hrtc
  have hstep0 : smallDeclStepReln env
      (st, .decl (.dmod mn ds), [])
      (st, .env emptyDecEnv, [.cdmod mn emptyDecEnv ds]) := by
    simp [smallDeclStepReln, smallDeclStep]
  simp only [smallEvalDec]
  exact Relation.ReflTransGen.head hstep0 hrtc'

private theorem smallEvalDecsRerrDmodAux {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      SmallEvalDecs env st decs res →
      ∀ (st' : State σ) (err : ErrorResult Value)
        (envc envb enva : SemEnv Value) (mn : ModN),
        res = (st', .err err) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        ∃ dst : DeclEval × DeclCtxt,
          Relation.ReflTransGen (smallDeclStepReln enva)
            (st, .env envc, [.cdmod mn envb decs]) (st', dst.1, dst.2) ∧
          smallDeclStep enva (st', dst.1, dst.2) =
            rerrToDeclStepResult err := by
  intro env st decs res hdecs
  refine SmallEvalDecs.rec (σ := σ)
    (motive := fun env st decs res _ =>
      ∀ (st' : State σ) (err : ErrorResult Value)
        (envc envb enva : SemEnv Value) (mn : ModN),
        res = (st', .err err) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        ∃ dst : DeclEval × DeclCtxt,
          Relation.ReflTransGen (smallDeclStepReln enva)
            (st, .env envc, [.cdmod mn envb decs]) (st', dst.1, dst.2) ∧
          smallDeclStep enva (st', dst.1, dst.2) =
            rerrToDeclStepResult err)
    ?_ ?_ ?_ hdecs
  · intro benv st0 st' err envc envb enva mn hres henv
    injection hres with _ hres2
    cases hres2
  · intro benv d ds env1 rTail st0 st1 st2 hdec hrest ih
      st' err envc envb enva mn hres henv
    cases rTail with
    | val tailEnv =>
        simp only [combineDecResult] at hres
        injection hres with _ hres2
        cases hres2
    | err errTail =>
        simp only [combineDecResult] at hres
        injection hres with hst hres2
        injection hres2 with herr
        rw [← hst, ← herr]
        let extra : DeclCtxt :=
          [.cdmod mn (extendDecEnv envc envb) ds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        have hdecWeaken : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra)
            (st1, .env env1, extra) := by
          have hw := smallEvalDec_ctxtWeaken benv enva st0 d st1 (.val env1)
            extra hdec (hcol.trans henv.symm)
          simpa only using hw
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdmod mn envb (d :: ds)])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        have hprefix := Relation.ReflTransGen.head hstep0 hdecWeaken
        have henvTail : extendDecEnv env1 benv =
            extendDecEnv (extendDecEnv env1 (extendDecEnv envc envb))
              enva := by
          rw [henv]
          exact extendDecEnv_assoc_hol env1 (extendDecEnv envc envb) enva
        obtain ⟨dst, hrtcTail, hstepTail⟩ :=
          ih st2 errTail env1 (extendDecEnv envc envb) enva mn
            rfl henvTail
        exact ⟨dst, hprefix.trans hrtcTail, hstepTail⟩
  · intro benv d ds e st0 st1 hdec
      st' err envc envb enva mn hres henv
    injection hres with hst hres2
    injection hres2 with herr
    rw [← hst, ← herr]
    cases e with
    | raise v =>
        let extra : DeclCtxt :=
          [.cdmod mn (extendDecEnv envc envb) ds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        obtain ⟨dst, hrtcW, hstepW⟩ := smallEvalDec_ctxtWeaken benv enva st0 d
          st1 (.err (.raise v)) extra hdec (hcol.trans henv.symm)
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdmod mn envb (d :: ds)])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        exact ⟨dst, Relation.ReflTransGen.head hstep0 hrtcW, hstepW⟩
    | abort a =>
        let extra : DeclCtxt :=
          [.cdmod mn (extendDecEnv envc envb) ds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        obtain ⟨dst, hrtcW, hstepW⟩ := smallEvalDec_ctxtWeaken benv enva st0 d
          st1 (.err (.abort a)) extra hdec (hcol.trans henv.symm)
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdmod mn envb (d :: ds)])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        exact ⟨dst, Relation.ReflTransGen.head hstep0 hrtcW, hstepW⟩

/-- HOL `small_eval_decs_Rerr_Dmod_lemma`
    (`smallStepPropsScript.sml:1357-1385`).
    Proof-length note: HOL's proof is 20 lines; this port is about 6.8x that,
    counting the wrapper, Aux and shared `smallEvalDec_ctxtWeaken` helper
    (47 lines), because the induction unfolds the error step and weakens both
    its closure and final step explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rerr_Dmod_lemma" 1357]
theorem smallEvalDecsRerrDmodLemma {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (st' : State σ) (err : ErrorResult Value)
      (envc envb enva : SemEnv Value) (mn : ModN),
      SmallEvalDecs env st decs (st', .err err) ∧
        env = extendDecEnv (extendDecEnv envc envb) enva →
      ∃ dst : DeclEval × DeclCtxt,
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdmod mn envb decs]) (st', dst.1, dst.2) ∧
        smallDeclStep enva (st', dst.1, dst.2) =
          rerrToDeclStepResult err := by
  intro env st decs st' err envc envb enva mn h
  obtain ⟨hdecs, henv⟩ := h
  exact smallEvalDecsRerrDmodAux env st decs (st', .err err) hdecs
    st' err envc envb enva mn rfl henv

/-- HOL `small_eval_decs_Rerr_Dmod`
    (`smallStepPropsScript.sml:1387-1399`).
    Proof-length note: HOL's proof is 7 lines; this port is about 4.6x that
    with the shared private `extendDecEnv_empty_left_hol` helper counted
    (25 own lines), because Lean routes through the private Aux induction with
    explicit result-pair cases and error-step weakening. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rerr_Dmod" 1387]
theorem smallEvalDecsRerrDmod {α β : Type} :
    ∀ (env : SemEnv Value) (st : State α) (ds : List Dec) (_res : β)
      (st' : State α) (err : ErrorResult Value) (mn : ModN),
      SmallEvalDecs env st ds (st', .err err) →
        smallEvalDec env (st, .decl (.dmod mn ds), [])
          (st', .err err) := by
  intro env st ds _res st' err mn h
  have henv : env =
      extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv) env := by
    simp [extendDecEnv_empty_left_hol]
  obtain ⟨dst, hrtc, hstep⟩ :=
    smallEvalDecsRerrDmodLemma env st ds st' err emptyDecEnv emptyDecEnv
      env mn ⟨h, henv⟩
  have hstep0 : smallDeclStepReln env
      (st, .decl (.dmod mn ds), [])
      (st, .env emptyDecEnv, [.cdmod mn emptyDecEnv ds]) := by
    simp [smallDeclStepReln, smallDeclStep]
  have hrtcFull := Relation.ReflTransGen.head hstep0 hrtc
  cases err with
  | raise v =>
      simp only [smallEvalDec]
      have hstep' : smallDeclStep env (st', dst.1, dst.2) =
          .draise v := by
        simpa [rerrToDeclStepResult] using hstep
      exact ⟨dst.1, dst.2, hrtcFull, hstep'⟩
  | abort a =>
      simp only [smallEvalDec]
      have hstep' : smallDeclStep env (st', dst.1, dst.2) =
          .dabort a := by
        simpa [rerrToDeclStepResult] using hstep
      exact ⟨dst.1, dst.2, hrtcFull, hstep'⟩

private theorem smallEvalDecsRvalDlocalLemma1Aux {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      SmallEvalDecs env st decs res →
      ∀ (st' : State σ) (new_env : SemEnv Value)
        (envc envb enva : SemEnv Value) (gds : List Dec),
        res = (st', .val new_env) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdlocalL envb decs gds])
          (st', .env emptyDecEnv,
            [.cdlocalG (extendDecEnv (extendDecEnv new_env envc) envb)
              emptyDecEnv gds]) := by
  intro env st decs res hdecs
  refine SmallEvalDecs.rec (σ := σ)
    (motive := fun env st decs res _ =>
      ∀ (st' : State σ) (new_env : SemEnv Value)
        (envc envb enva : SemEnv Value) (gds : List Dec),
        res = (st', .val new_env) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdlocalL envb decs gds])
          (st', .env emptyDecEnv,
            [.cdlocalG (extendDecEnv (extendDecEnv new_env envc) envb)
              emptyDecEnv gds]))
    ?_ ?_ ?_ hdecs
  · intro benv st0 st' new_env envc envb enva gds hres henv
    injection hres with hst hres2
    injection hres2 with hnew
    rw [← hst, ← hnew]
    have hstep : smallDeclStepReln enva
        (st0, .env envc, [.cdlocalL envb [] gds])
        (st0, .env emptyDecEnv,
          [.cdlocalG (extendDecEnv envc envb) emptyDecEnv gds]) := by
      simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
    simpa [extendDecEnv_empty_left_hol] using
      Relation.ReflTransGen.single hstep
  · intro benv d ds env1 rTail st0 st1 st2 hdec hrest ih
      st' new_env envc envb enva gds hres henv
    cases rTail with
    | val tailEnv =>
        simp only [combineDecResult] at hres
        injection hres with hst hres2
        injection hres2 with hnew
        rw [← hst, ← hnew]
        let extra : DeclCtxt :=
          [.cdlocalL (extendDecEnv envc envb) ds gds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        have hdecWeaken : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra)
            (st1, .env env1, extra) := by
          have hw := smallEvalDec_ctxtWeaken benv enva st0 d st1 (.val env1)
            extra hdec (hcol.trans henv.symm)
          simpa only using hw
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdlocalL envb (d :: ds) gds])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        have hprefix := Relation.ReflTransGen.head hstep0 hdecWeaken
        have henvTail : extendDecEnv env1 benv =
            extendDecEnv (extendDecEnv env1 (extendDecEnv envc envb))
              enva := by
          rw [henv]
          exact extendDecEnv_assoc_hol env1 (extendDecEnv envc envb) enva
        have hih := ih st2 tailEnv env1 (extendDecEnv envc envb) enva gds
          rfl henvTail
        have hih' : Relation.ReflTransGen (smallDeclStepReln enva)
            (st1, .env env1,
              [.cdlocalL (extendDecEnv envc envb) ds gds])
            (st2, .env emptyDecEnv,
              [.cdlocalG
                (extendDecEnv (extendDecEnv (extendDecEnv tailEnv env1) envc)
                  envb) emptyDecEnv gds]) := by
          simpa only [extendDecEnv_assoc_hol] using hih
        exact hprefix.trans hih'
    | err e =>
        simp only [combineDecResult] at hres
        injection hres with _ hres2
        cases hres2
  · intro benv d ds e st0 st1 hdec
      st' new_env envc envb enva gds hres henv
    injection hres with _ hres2
    cases hres2

/-- HOL `small_eval_decs_Rval_Dlocal_lemma_1`
    (`smallStepPropsScript.sml:1401-1420`).
    Proof-length note: HOL's proof is 11 lines; this port is about 11x that,
    counting the wrapper, Aux and shared `smallEvalDec_ctxtWeaken` helper
    (47 lines), because the induction records the cdlocalL continuation frame
    and association rewrites explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rval_Dlocal_lemma_1" 1401]
theorem smallEvalDecsRvalDlocalLemma1 {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (st' : State σ) (new_env : SemEnv Value)
      (envc envb enva : SemEnv Value) (gds : List Dec),
      SmallEvalDecs env st decs (st', .val new_env) ∧
        env = extendDecEnv (extendDecEnv envc envb) enva →
      Relation.ReflTransGen (smallDeclStepReln enva)
        (st, .env envc, [.cdlocalL envb decs gds])
        (st', .env emptyDecEnv,
          [.cdlocalG (extendDecEnv (extendDecEnv new_env envc) envb)
            emptyDecEnv gds]) := by
  intro env st decs st' new_env envc envb enva gds h
  obtain ⟨hdecs, henv⟩ := h
  exact smallEvalDecsRvalDlocalLemma1Aux env st decs (st', .val new_env)
    hdecs st' new_env envc envb enva gds rfl henv

private theorem smallEvalDecsRvalDlocalLemma2Aux {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      SmallEvalDecs env st decs res →
      ∀ (st' : State σ) (new_env : SemEnv Value)
        (envc lenv genv enva : SemEnv Value),
        res = (st', .val new_env) →
        env = extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
          enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdlocalG lenv genv decs])
          (st', .env (extendDecEnv (extendDecEnv new_env envc) genv), []) := by
  intro env st decs res hdecs
  refine SmallEvalDecs.rec (σ := σ)
    (motive := fun env st decs res _ =>
      ∀ (st' : State σ) (new_env : SemEnv Value)
        (envc lenv genv enva : SemEnv Value),
        res = (st', .val new_env) →
        env = extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
          enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdlocalG lenv genv decs])
          (st', .env (extendDecEnv (extendDecEnv new_env envc) genv), []))
    ?_ ?_ ?_ hdecs
  · intro benv st0 st' new_env envc lenv genv enva hres henv
    injection hres with hst hres2
    injection hres2 with hnew
    rw [← hst, ← hnew]
    have hstep : smallDeclStepReln enva
        (st0, .env envc, [.cdlocalG lenv genv []])
        (st0, .env (extendDecEnv envc genv), []) := by
      simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
    simpa [extendDecEnv_empty_left_hol] using
      Relation.ReflTransGen.single hstep
  · intro benv d ds env1 rTail st0 st1 st2 hdec hrest ih
      st' new_env envc lenv genv enva hres henv
    cases rTail with
    | val tailEnv =>
        simp only [combineDecResult] at hres
        injection hres with hst hres2
        injection hres2 with hnew
        rw [← hst, ← hnew]
        let extra : DeclCtxt :=
          [.cdlocalG lenv (extendDecEnv envc genv) ds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
              enva := by
          simp [extra, collapseEnv]
        have hdecWeaken : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra)
            (st1, .env env1, extra) := by
          have hw := smallEvalDec_ctxtWeaken benv enva st0 d st1 (.val env1)
            extra hdec (hcol.trans henv.symm)
          simpa only using hw
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdlocalG lenv genv (d :: ds)])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        have hprefix := Relation.ReflTransGen.head hstep0 hdecWeaken
        have henvTail : extendDecEnv env1 benv =
            extendDecEnv (extendDecEnv (extendDecEnv env1
              (extendDecEnv envc genv)) lenv) enva := by
          rw [henv]
          rw [extendDecEnv_assoc_hol env1
            (extendDecEnv (extendDecEnv envc genv) lenv) enva]
          rw [extendDecEnv_assoc_hol env1 (extendDecEnv envc genv) lenv]
        have hih := ih st2 tailEnv env1 lenv (extendDecEnv envc genv)
          enva rfl henvTail
        have hih' : Relation.ReflTransGen (smallDeclStepReln enva)
            (st1, .env env1,
              [.cdlocalG lenv (extendDecEnv envc genv) ds])
            (st2, .env (extendDecEnv (extendDecEnv (extendDecEnv tailEnv env1)
              envc) genv), []) := by
          simpa only [extendDecEnv_assoc_hol] using hih
        exact hprefix.trans hih'
    | err e =>
        simp only [combineDecResult] at hres
        injection hres with _ hres2
        cases hres2
  · intro benv d ds e st0 st1 hdec
      st' new_env envc lenv genv enva hres henv
    injection hres with _ hres2
    cases hres2

/-- HOL `small_eval_decs_Rval_Dlocal_lemma_2`
    (`smallStepPropsScript.sml:1422-1440`).
    Proof-length note: HOL's proof is 11 lines; this port is about 11x that,
    counting the wrapper, Aux and shared `smallEvalDec_ctxtWeaken` helper
    (47 lines), because the induction records the cdlocalG continuation frame
    and association rewrites explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rval_Dlocal_lemma_2" 1422]
theorem smallEvalDecsRvalDlocalLemma2 {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (st' : State σ) (new_env : SemEnv Value)
      (envc lenv genv enva : SemEnv Value),
      SmallEvalDecs env st decs (st', .val new_env) ∧
        env = extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
          enva →
      Relation.ReflTransGen (smallDeclStepReln enva)
        (st, .env envc, [.cdlocalG lenv genv decs])
        (st', .env (extendDecEnv (extendDecEnv new_env envc) genv), []) := by
  intro env st decs st' new_env envc lenv genv enva h
  obtain ⟨hdecs, henv⟩ := h
  exact smallEvalDecsRvalDlocalLemma2Aux env st decs (st', .val new_env)
    hdecs st' new_env envc lenv genv enva rfl henv

/-- HOL `small_eval_decs_Rval_Dlocal`
    (`smallStepPropsScript.sml:1442-1457`).
    Proof-length note: HOL's proof is 9 lines; this port is about 19x that
    with the private `smallEvalDecsRvalDlocalLemma2Aux` helper, the shared
    `smallEvalDec_ctxtWeaken`, `extendDecEnv_assoc_hol` and empty-environment
    helpers counted (29 own lines), because Lean applies the two local lemmas
    through explicit empty-env rewrites and composes the closure steps. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rval_Dlocal" 1442]
theorem smallEvalDecsRvalDlocal {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (lds : List Dec)
      (st' : State σ) (lenv : SemEnv Value) (gds : List Dec)
      (st'' : State σ) (genv : SemEnv Value),
      SmallEvalDecs env st lds (st', .val lenv) ∧
        SmallEvalDecs (extendDecEnv lenv env) st' gds (st'', .val genv) →
      smallEvalDec env (st, .decl (.dlocal lds gds), [])
        (st'', .val genv) := by
  intro env st lds st' lenv gds st'' genv h
  obtain ⟨h1, h2⟩ := h
  have henv1 : env =
      extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv) env := by
    simp [extendDecEnv_empty_left_hol]
  have hrtc1 := smallEvalDecsRvalDlocalLemma1 env st lds st' lenv
    emptyDecEnv emptyDecEnv env gds ⟨h1, henv1⟩
  have hrtc1' : Relation.ReflTransGen (smallDeclStepReln env)
      (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv lds gds])
      (st', .env emptyDecEnv,
        [.cdlocalG lenv emptyDecEnv gds]) := by
    simpa [extendDecEnv_empty_right_hol] using hrtc1
  have henv2 : extendDecEnv lenv env =
      extendDecEnv (extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv)
        lenv) env := by
    simp [extendDecEnv_empty_left_hol]
  have hrtc2 := smallEvalDecsRvalDlocalLemma2Aux
    (extendDecEnv lenv env) st' gds (st'', .val genv) h2
    st'' genv emptyDecEnv lenv emptyDecEnv env rfl henv2
  have hrtc2' : Relation.ReflTransGen (smallDeclStepReln env)
      (st', .env emptyDecEnv, [.cdlocalG lenv emptyDecEnv gds])
      (st'', .env genv, []) := by
    simpa [extendDecEnv_empty_right_hol] using hrtc2
  have hstep0 : smallDeclStepReln env
      (st, .decl (.dlocal lds gds), [])
      (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv lds gds]) := by
    simp [smallDeclStepReln, smallDeclStep]
  simp only [smallEvalDec]
  exact Relation.ReflTransGen.head hstep0 (hrtc1'.trans hrtc2')

private theorem smallEvalDecsRerrDlocalLemma1Aux {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      SmallEvalDecs env st decs res →
      ∀ (st' : State σ) (err : ErrorResult Value)
        (envc envb enva : SemEnv Value) (gds : List Dec),
        res = (st', .err err) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        ∃ dst : DeclEval × DeclCtxt,
          Relation.ReflTransGen (smallDeclStepReln enva)
            (st, .env envc, [.cdlocalL envb decs gds])
            (st', dst.1, dst.2) ∧
          smallDeclStep enva (st', dst.1, dst.2) =
            rerrToDeclStepResult err := by
  intro env st decs res hdecs
  refine SmallEvalDecs.rec (σ := σ)
    (motive := fun env st decs res _ =>
      ∀ (st' : State σ) (err : ErrorResult Value)
        (envc envb enva : SemEnv Value) (gds : List Dec),
        res = (st', .err err) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        ∃ dst : DeclEval × DeclCtxt,
          Relation.ReflTransGen (smallDeclStepReln enva)
            (st, .env envc, [.cdlocalL envb decs gds])
            (st', dst.1, dst.2) ∧
          smallDeclStep enva (st', dst.1, dst.2) =
            rerrToDeclStepResult err)
    ?_ ?_ ?_ hdecs
  · intro benv st0 st' err envc envb enva gds hres henv
    injection hres with _ hres2
    cases hres2
  · intro benv d ds env1 rTail st0 st1 st2 hdec hrest ih
      st' err envc envb enva gds hres henv
    cases rTail with
    | val tailEnv =>
        simp only [combineDecResult] at hres
        injection hres with _ hres2
        cases hres2
    | err errTail =>
        simp only [combineDecResult] at hres
        injection hres with hst hres2
        injection hres2 with herr
        rw [← hst, ← herr]
        let extra : DeclCtxt :=
          [.cdlocalL (extendDecEnv envc envb) ds gds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        have hdecWeaken : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra)
            (st1, .env env1, extra) := by
          have hw := smallEvalDec_ctxtWeaken benv enva st0 d st1 (.val env1)
            extra hdec (hcol.trans henv.symm)
          simpa only using hw
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdlocalL envb (d :: ds) gds])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        have hprefix := Relation.ReflTransGen.head hstep0 hdecWeaken
        have henvTail : extendDecEnv env1 benv =
            extendDecEnv (extendDecEnv env1 (extendDecEnv envc envb))
              enva := by
          rw [henv]
          exact extendDecEnv_assoc_hol env1 (extendDecEnv envc envb) enva
        obtain ⟨dst, hrtcTail, hstepTail⟩ :=
          ih st2 errTail env1 (extendDecEnv envc envb) enva gds
            rfl henvTail
        exact ⟨dst, hprefix.trans hrtcTail, hstepTail⟩
  · intro benv d ds e st0 st1 hdec
      st' err envc envb enva gds hres henv
    injection hres with hst hres2
    injection hres2 with herr
    rw [← hst, ← herr]
    cases e with
    | raise v =>
        let extra : DeclCtxt :=
          [.cdlocalL (extendDecEnv envc envb) ds gds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        obtain ⟨dst, hrtcW, hstepW⟩ := smallEvalDec_ctxtWeaken benv enva st0 d
          st1 (.err (.raise v)) extra hdec (hcol.trans henv.symm)
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdlocalL envb (d :: ds) gds])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        exact ⟨dst, Relation.ReflTransGen.head hstep0 hrtcW, hstepW⟩
    | abort a =>
        let extra : DeclCtxt :=
          [.cdlocalL (extendDecEnv envc envb) ds gds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        obtain ⟨dst, hrtcW, hstepW⟩ := smallEvalDec_ctxtWeaken benv enva st0 d
          st1 (.err (.abort a)) extra hdec (hcol.trans henv.symm)
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdlocalL envb (d :: ds) gds])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        exact ⟨dst, Relation.ReflTransGen.head hstep0 hrtcW, hstepW⟩

/-- HOL `small_eval_decs_Rerr_Dlocal_lemma_1`
    (`smallStepPropsScript.sml:1459-1484`).
    Proof-length note: HOL's proof is 17 lines; this port is about 8x that,
    counting the wrapper, Aux and shared `smallEvalDec_ctxtWeaken` helper
    (47 lines), because the induction unfolds the error step and weakens the
    cdlocalL continuation closure and final step explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rerr_Dlocal_lemma_1" 1459]
theorem smallEvalDecsRerrDlocalLemma1 {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (st' : State σ) (err : ErrorResult Value)
      (envc envb enva : SemEnv Value) (gds : List Dec),
      SmallEvalDecs env st decs (st', .err err) ∧
        env = extendDecEnv (extendDecEnv envc envb) enva →
      ∃ dst : DeclEval × DeclCtxt,
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdlocalL envb decs gds])
          (st', dst.1, dst.2) ∧
        smallDeclStep enva (st', dst.1, dst.2) =
          rerrToDeclStepResult err := by
  intro env st decs st' err envc envb enva gds h
  obtain ⟨hdecs, henv⟩ := h
  exact smallEvalDecsRerrDlocalLemma1Aux env st decs (st', .err err) hdecs
    st' err envc envb enva gds rfl henv

private theorem smallEvalDecsRerrDlocalLemma2Aux {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      SmallEvalDecs env st decs res →
      ∀ (st' : State σ) (err : ErrorResult Value)
        (envc lenv genv enva : SemEnv Value),
        res = (st', .err err) →
        env = extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
          enva →
        ∃ dst : DeclEval × DeclCtxt,
          Relation.ReflTransGen (smallDeclStepReln enva)
            (st, .env envc, [.cdlocalG lenv genv decs])
            (st', dst.1, dst.2) ∧
          smallDeclStep enva (st', dst.1, dst.2) =
            rerrToDeclStepResult err := by
  intro env st decs res hdecs
  refine SmallEvalDecs.rec (σ := σ)
    (motive := fun env st decs res _ =>
      ∀ (st' : State σ) (err : ErrorResult Value)
        (envc lenv genv enva : SemEnv Value),
        res = (st', .err err) →
        env = extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
          enva →
        ∃ dst : DeclEval × DeclCtxt,
          Relation.ReflTransGen (smallDeclStepReln enva)
            (st, .env envc, [.cdlocalG lenv genv decs])
            (st', dst.1, dst.2) ∧
          smallDeclStep enva (st', dst.1, dst.2) =
            rerrToDeclStepResult err)
    ?_ ?_ ?_ hdecs
  · intro benv st0 st' err envc lenv genv enva hres henv
    injection hres with _ hres2
    cases hres2
  · intro benv d ds env1 rTail st0 st1 st2 hdec hrest ih
      st' err envc lenv genv enva hres henv
    cases rTail with
    | val tailEnv =>
        simp only [combineDecResult] at hres
        injection hres with _ hres2
        cases hres2
    | err errTail =>
        simp only [combineDecResult] at hres
        injection hres with hst hres2
        injection hres2 with herr
        rw [← hst, ← herr]
        let extra : DeclCtxt :=
          [.cdlocalG lenv (extendDecEnv envc genv) ds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
              enva := by
          simp [extra, collapseEnv]
        have hdecWeaken : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra)
            (st1, .env env1, extra) := by
          have hw := smallEvalDec_ctxtWeaken benv enva st0 d st1 (.val env1)
            extra hdec (hcol.trans henv.symm)
          simpa only using hw
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdlocalG lenv genv (d :: ds)])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        have hprefix := Relation.ReflTransGen.head hstep0 hdecWeaken
        have henvTail : extendDecEnv env1 benv =
            extendDecEnv (extendDecEnv (extendDecEnv env1
              (extendDecEnv envc genv)) lenv) enva := by
          rw [henv]
          rw [extendDecEnv_assoc_hol env1
            (extendDecEnv (extendDecEnv envc genv) lenv) enva]
          rw [extendDecEnv_assoc_hol env1 (extendDecEnv envc genv) lenv]
        obtain ⟨dst, hrtcTail, hstepTail⟩ :=
          ih st2 errTail env1 lenv (extendDecEnv envc genv) enva
            rfl henvTail
        exact ⟨dst, hprefix.trans hrtcTail, hstepTail⟩
  · intro benv d ds e st0 st1 hdec
      st' err envc lenv genv enva hres henv
    injection hres with hst hres2
    injection hres2 with herr
    rw [← hst, ← herr]
    cases e with
    | raise v =>
        let extra : DeclCtxt :=
          [.cdlocalG lenv (extendDecEnv envc genv) ds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
              enva := by
          simp [extra, collapseEnv]
        obtain ⟨dst, hrtcW, hstepW⟩ := smallEvalDec_ctxtWeaken benv enva st0 d
          st1 (.err (.raise v)) extra hdec (hcol.trans henv.symm)
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdlocalG lenv genv (d :: ds)])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        exact ⟨dst, Relation.ReflTransGen.head hstep0 hrtcW, hstepW⟩
    | abort a =>
        let extra : DeclCtxt :=
          [.cdlocalG lenv (extendDecEnv envc genv) ds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
              enva := by
          simp [extra, collapseEnv]
        obtain ⟨dst, hrtcW, hstepW⟩ := smallEvalDec_ctxtWeaken benv enva st0 d
          st1 (.err (.abort a)) extra hdec (hcol.trans henv.symm)
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc, [.cdlocalG lenv genv (d :: ds)])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        exact ⟨dst, Relation.ReflTransGen.head hstep0 hrtcW, hstepW⟩

/-- HOL `small_eval_decs_Rerr_Dlocal_lemma_2`
    (`smallStepPropsScript.sml:1486-1511`).
    Proof-length note: HOL's proof is 17 lines; this port is about 8.4x that,
    counting the wrapper, Aux and shared `smallEvalDec_ctxtWeaken` helper
    (47 lines), because the induction unfolds the error step and weakens the
    cdlocalG continuation closure and final step explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rerr_Dlocal_lemma_2" 1486]
theorem smallEvalDecsRerrDlocalLemma2 {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (st' : State σ) (err : ErrorResult Value)
      (envc lenv genv enva : SemEnv Value),
      SmallEvalDecs env st decs (st', .err err) ∧
        env = extendDecEnv (extendDecEnv (extendDecEnv envc genv) lenv)
          enva →
      ∃ dst : DeclEval × DeclCtxt,
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdlocalG lenv genv decs])
          (st', dst.1, dst.2) ∧
        smallDeclStep enva (st', dst.1, dst.2) =
          rerrToDeclStepResult err := by
  intro env st decs st' err envc lenv genv enva h
  obtain ⟨hdecs, henv⟩ := h
  exact smallEvalDecsRerrDlocalLemma2Aux env st decs (st', .err err) hdecs
    st' err envc lenv genv enva rfl henv

private theorem smallEvalDec_err_of_step {σ : Type} (env : SemEnv Value)
    (start : SmallDeclState σ) (dst : DeclEval × DeclCtxt)
    (st' : State σ) (err : ErrorResult Value)
    (hrtc : Relation.ReflTransGen (smallDeclStepReln env) start (st', dst.1, dst.2))
    (hstep : smallDeclStep env (st', dst.1, dst.2) = rerrToDeclStepResult err) :
    smallEvalDec env start (st', .err err) := by
  cases err with
  | raise v =>
      simp only [smallEvalDec, rerrToDeclStepResult] at hstep ⊢
      exact ⟨dst.1, dst.2, hrtc, hstep⟩
  | abort a =>
      simp only [smallEvalDec, rerrToDeclStepResult] at hstep ⊢
      exact ⟨dst.1, dst.2, hrtc, hstep⟩

/-- HOL `small_eval_decs_Rerr_Dlocal`
    (`smallStepPropsScript.sml:1513-1528`).
    Proof-length note: HOL's proof is 7 lines; this port is about 29.1x that
    with the private `smallEvalDecsRerrDlocalLemma2Aux` and
    `smallEvalDec_err_of_step` helpers, the shared `smallEvalDec_ctxtWeaken`,
    `extendDecEnv_assoc_hol` and empty-environment helpers counted
    (34 own lines), because Lean splits the disjunction, rewrites the empty
    environments, and assembles the error step through a private helper. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_eval_decs_Rerr_Dlocal" 1513]
theorem smallEvalDecsRerrDlocal {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (lds gds : List Dec)
      (st' : State σ) (err : ErrorResult Value),
      (SmallEvalDecs env st lds (st', .err err) ∨
        ∃ (st'' : State σ) (new_env : SemEnv Value),
          SmallEvalDecs env st lds (st'', .val new_env) ∧
          SmallEvalDecs (extendDecEnv new_env env) st'' gds
            (st', .err err)) →
      smallEvalDec env (st, .decl (.dlocal lds gds), [])
        (st', .err err) := by
  intro env st lds gds st' err h
  have henv : env =
      extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv) env := by
    simp [extendDecEnv_empty_left_hol]
  have hstep0 : smallDeclStepReln env
      (st, .decl (.dlocal lds gds), [])
      (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv lds gds]) := by
    simp [smallDeclStepReln, smallDeclStep]
  cases h with
  | inl h1 =>
      obtain ⟨dst, hrtc, hstep⟩ :=
        smallEvalDecsRerrDlocalLemma1 env st lds st' err
          emptyDecEnv emptyDecEnv env gds ⟨h1, henv⟩
      exact smallEvalDec_err_of_step env _ dst st' err
        (Relation.ReflTransGen.head hstep0 hrtc) hstep
  | inr h2 =>
      rcases h2 with ⟨st'', new_env, h1, h2⟩
      have hrtc1 := smallEvalDecsRvalDlocalLemma1 env st lds st'' new_env
        emptyDecEnv emptyDecEnv env gds ⟨h1, henv⟩
      have hrtc1' : Relation.ReflTransGen (smallDeclStepReln env)
          (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv lds gds])
          (st'', .env emptyDecEnv,
            [.cdlocalG new_env emptyDecEnv gds]) := by
        simpa [extendDecEnv_empty_right_hol] using hrtc1
      have henv2 : extendDecEnv new_env env =
          extendDecEnv (extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv)
            new_env) env := by
        simp [extendDecEnv_empty_left_hol]
      obtain ⟨dst, hrtc2, hstep2⟩ :=
        smallEvalDecsRerrDlocalLemma2Aux (extendDecEnv new_env env)
          st'' gds (st', .err err) h2 st' err emptyDecEnv new_env
          emptyDecEnv env rfl henv2
      exact smallEvalDec_err_of_step env _ dst st' err
        (Relation.ReflTransGen.head hstep0 (hrtc1'.trans hrtc2)) hstep2

/-- HOL `small_decl_diverges_prefix`
    (`smallStepPropsScript.sml:1530-1539`).
    Proof-length note: HOL's proof is 3 lines, and this port is about 3.3x that,
    because Lean cases the confluence outcome and the closure head
    explicitly instead of using `gvs` and `goal_assum`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_decl_diverges_prefix" 1530]
theorem smallDeclDivergesPrefix {σ : Type} :
    ∀ (env : SemEnv Value) (a b : SmallDeclState σ),
      Relation.ReflTransGen (smallDeclStepReln env) a b ∧
        smallDeclDiverges env b →
      smallDeclDiverges env a := by
  intro env a b h
  obtain ⟨hab, hdiv⟩ := h
  intro b' hab'
  have hconfl := rtcDeclStepConfl env a b b' ⟨hab, hab'⟩
  rcases hconfl with ⟨_, hbb'⟩ | ⟨_, hb'b⟩
  · exact hdiv b' hbb'
  · rcases Relation.ReflTransGen.cases_head hb'b with hEq | ⟨c, hstep, _⟩
    · rw [hEq]
      exact hdiv b Relation.ReflTransGen.refl
    · exact ⟨c, hstep⟩

/-- HOL `small_decl_diverges_suffix`
    (`smallStepPropsScript.sml:1541-1550`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_decl_diverges_suffix" 1541]
theorem smallDeclDivergesSuffix {σ : Type} :
    ∀ (env : SemEnv Value) (a b : SmallDeclState σ),
      Relation.ReflTransGen (smallDeclStepReln env) b a ∧
        smallDeclDiverges env b →
      smallDeclDiverges env a := by
  intro env a b h
  obtain ⟨hba, hdiv⟩ := h
  intro c hac
  exact hdiv c (hba.trans hac)

private theorem smallDeclStepReln_expVal_of_step {σ : Type}
    (benv : SemEnv Value) (st : State σ) (env : SemEnv Value)
    (ev : ExpValExn) (cs : List SmallCtxt) (locs : Locs) (p : Pat)
    (dcs : DeclCtxt) (b : SmallDeclState σ)
    (hstep : smallDeclStepReln benv
      (st, .expVal env ev cs locs p, dcs) b)
    (hnext : ∃ res : SmallStepState σ,
      smallEStepReln (env, (st.refs, st.ffi), ev, cs) res) :
    ∃ (st' : State σ) (env' : SemEnv Value) (ev' : ExpValExn)
      (cs' : List SmallCtxt),
      b = (st', .expVal env' ev' cs' locs p, dcs) ∧
      smallEStepReln (env, (st.refs, st.ffi), ev, cs)
        (env', (st'.refs, st'.ffi), ev', cs') := by
  obtain ⟨res, hres⟩ := hnext
  rcases res with ⟨env', stffi', ev', cs'⟩
  rcases stffi' with ⟨refs', ffi'⟩
  have hresEq : smallEStep (env, (st.refs, st.ffi), ev, cs) =
      .estep (env', (refs', ffi'), ev', cs') := hres
  cases ev with
  | val v =>
      cases cs with
      | nil =>
          simp [smallEStep, smallContinue] at hresEq
      | cons frame rest =>
          simp only [smallDeclStepReln, smallDeclStep] at hstep
          rw [hresEq] at hstep
          cases hstep
          exact ⟨{ st with refs := refs', ffi := ffi' }, env', ev', cs',
            rfl, by simpa using hres⟩
  | exn v =>
      cases cs with
      | nil =>
          simp [smallEStep] at hresEq
      | cons frame rest =>
          simp only [smallDeclStepReln, smallDeclStep] at hstep
          rw [hresEq] at hstep
          cases hstep
          exact ⟨{ st with refs := refs', ffi := ffi' }, env', ev', cs',
            rfl, by simpa using hres⟩
  | exp e =>
      cases cs with
      | nil =>
          simp only [smallDeclStepReln, smallDeclStep] at hstep
          rw [hresEq] at hstep
          cases hstep
          exact ⟨{ st with refs := refs', ffi := ffi' }, env', ev', cs',
            rfl, by simpa using hres⟩
      | cons frame rest =>
          simp only [smallDeclStepReln, smallDeclStep] at hstep
          rw [hresEq] at hstep
          cases hstep
          exact ⟨{ st with refs := refs', ffi := ffi' }, env', ev', cs',
            rfl, by simpa using hres⟩

private theorem smallDeclStepReln_expVal_invariant {σ : Type}
    (benv : SemEnv Value) (locs : Locs) (p : Pat) (dcs : DeclCtxt) :
    ∀ (a b : SmallDeclState σ),
      Relation.ReflTransGen (smallDeclStepReln benv) a b →
      ∀ (st : State σ) (env : SemEnv Value) (ev : ExpValExn)
        (cs : List SmallCtxt),
        a = (st, .expVal env ev cs locs p, dcs) →
        (∀ res : SmallStepState σ,
          Relation.ReflTransGen smallEStepReln
              (env, (st.refs, st.ffi), ev, cs) res →
            ∃ res' : SmallStepState σ, smallEStepReln res res') →
        ∃ (st' : State σ) (env' : SemEnv Value) (ev' : ExpValExn)
          (cs' : List SmallCtxt),
          b = (st', .expVal env' ev' cs' locs p, dcs) ∧
          Relation.ReflTransGen smallEStepReln
            (env, (st.refs, st.ffi), ev, cs)
            (env', (st'.refs, st'.ffi), ev', cs') := by
  intro a b h
  induction h with
  | refl =>
      intro st env ev cs ha hcont
      subst ha
      exact ⟨st, env, ev, cs, rfl, Relation.ReflTransGen.refl⟩
  | @tail mid last hrtc hstep ih =>
      intro st env ev cs ha hcont
      obtain ⟨stm, envm, evm, csm, hmidEq, hrtcE⟩ :=
        ih st env ev cs ha hcont
      rw [hmidEq] at hstep
      have hnext : ∃ res : SmallStepState σ,
          smallEStepReln (envm, (stm.refs, stm.ffi), evm, csm) res :=
        hcont (envm, (stm.refs, stm.ffi), evm, csm) hrtcE
      obtain ⟨stl, envl, evl, csl, hlastEq, hstepE⟩ :=
        smallDeclStepReln_expVal_of_step benv stm envm evm csm locs p
          dcs last hstep hnext
      exact ⟨stl, envl, evl, csl, hlastEq,
        hrtcE.trans (Relation.ReflTransGen.single hstepE)⟩

/-- HOL `small_decl_diverges_ExpVal_lemma` (`smallStepPropsScript.sml:1552`,
    source-local).
    Proof-length note: HOL's proof is 24 lines; this port is about 4x that with
    the private invariant helpers counted, because the closure induction and
    every value/exception/expression case are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_decl_diverges_ExpVal_lemma"]
theorem smallDeclDivergesExpValLemma {σ : Type} :
    ∀ (benv : SemEnv Value) (st : State σ) (env : SemEnv Value)
      (ev : ExpValExn) (cs : List SmallCtxt) (locs : Locs) (p : Pat)
      (dcs : DeclCtxt) (b : SmallDeclState σ),
      Relation.ReflTransGen (smallDeclStepReln benv)
          (st, .expVal env ev cs locs p, dcs) b ∧
        (∀ res : SmallStepState σ,
          Relation.ReflTransGen smallEStepReln
              (env, (st.refs, st.ffi), ev, cs) res →
            ∃ res' : SmallStepState σ,
              smallEStepReln res res') →
      ∃ c : SmallDeclState σ, smallDeclStepReln benv b c := by
  intro benv st env ev cs locs p dcs b h
  obtain ⟨hrtc, hcont⟩ := h
  obtain ⟨st', env', ev', cs', hbEq, hrtcE⟩ :=
    smallDeclStepReln_expVal_invariant benv locs p dcs
      (st, .expVal env ev cs locs p, dcs) b hrtc
      st env ev cs rfl hcont
  obtain ⟨res', hstepE⟩ :=
    hcont (env', (st'.refs, st'.ffi), ev', cs') hrtcE
  rcases res' with ⟨env'', stffi'', ev'', cs''⟩
  have hdecl := smallEStepReln_declStepReln env' (st'.refs, st'.ffi)
    ev' cs' env'' stffi'' ev'' cs'' benv st' locs p dcs hstepE
  rw [hbEq]
  exact ⟨_, by simpa using hdecl⟩

/-- HOL `small_decl_diverges_ExpVal`
    (`smallStepPropsScript.sml:1585-1594`).
    Proof-length note: HOL's proof is 4 lines, and this port is about 3x that,
    because Lean inducts over the declaration evaluation and handles the
    expression forms and vacuous witness explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "small_decl_diverges_ExpVal" 1585]
theorem smallDeclDivergesExpVal {σ α β : Type} :
    ∀ (_env : α) (st : State σ) (_e : β) (benv : SemEnv Value)
      (env : SemEnv Value) (e : AstHOL.Exp) (locs : Locs) (pat : Pat)
      (dcs : DeclCtxt),
      smallEDiverges env (st.refs, st.ffi) e →
        smallDeclDiverges benv
          (st, .expVal env (.exp e) [] locs pat, dcs) := by
  intro _env st _e benv env e locs pat dcs hdiv b hrtc
  have hcont : ∀ res : SmallStepState σ,
      Relation.ReflTransGen smallEStepReln
          (env, (st.refs, st.ffi), .exp e, []) res →
        ∃ res' : SmallStepState σ, smallEStepReln res res' := by
    intro res hres
    rcases res with ⟨env0, s0, ev0, cs0⟩
    rcases hdiv env0 s0 ev0 cs0 hres with
      ⟨env1, s1, ev1, cs1, hstep⟩
    exact ⟨(env1, s1, ev1, cs1), hstep⟩
  exact smallDeclDivergesExpValLemma benv st env (.exp e) [] locs pat dcs
    b ⟨hrtc, hcont⟩

private theorem declStepToDmodAux {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      SmallEvalDecs env st decs res →
      ∀ (mid : Dec) (right : List Dec) (sm : State σ)
        (envm : SemEnv Value) (envc envb enva : SemEnv Value) (mn : ModN),
        res = (sm, .val envm) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdmod mn envb (decs ++ [mid] ++ right)])
          (sm, .decl mid,
            [.cdmod mn (extendDecEnv (extendDecEnv envm envc) envb) right]) := by
  intro env st decs res hdecs
  refine SmallEvalDecs.rec (σ := σ)
    (motive := fun env st decs res _ =>
      ∀ (mid : Dec) (right : List Dec) (sm : State σ)
        (envm : SemEnv Value) (envc envb enva : SemEnv Value) (mn : ModN),
        res = (sm, .val envm) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdmod mn envb (decs ++ [mid] ++ right)])
          (sm, .decl mid,
            [.cdmod mn (extendDecEnv (extendDecEnv envm envc) envb) right]))
    ?_ ?_ ?_ hdecs
  · intro benv st0 mid right sm envm envc envb enva mn hres henv
    injection hres with hst hres2
    injection hres2 with hnew
    rw [← hst, ← hnew]
    have hstep : smallDeclStepReln enva
        (st0, .env envc, [.cdmod mn envb (mid :: right)])
        (st0, .decl mid,
          [.cdmod mn (extendDecEnv envc envb) right]) := by
      simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
    simpa [extendDecEnv_empty_left_hol, List.append_assoc] using
      Relation.ReflTransGen.single hstep
  · intro benv d ds env1 rTail st0 st1 st2 hdec hrest ih
      mid right sm envm envc envb enva mn hres henv
    cases rTail with
    | val tailEnv =>
        simp only [combineDecResult] at hres
        injection hres with hst hres2
        injection hres2 with hnew
        rw [← hst, ← hnew]
        let extra : DeclCtxt :=
          [.cdmod mn (extendDecEnv envc envb) (ds ++ [mid] ++ right)]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        have hdecWeaken : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra)
            (st1, .env env1, extra) := by
          have hw := smallEvalDec_ctxtWeaken benv enva st0 d st1 (.val env1)
            extra hdec (hcol.trans henv.symm)
          simpa only using hw
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc,
              [.cdmod mn envb (d :: (ds ++ [mid] ++ right))])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        have hprefix := Relation.ReflTransGen.head hstep0 hdecWeaken
        have henvTail : extendDecEnv env1 benv =
            extendDecEnv (extendDecEnv env1 (extendDecEnv envc envb))
              enva := by
          rw [henv]
          exact extendDecEnv_assoc_hol env1 (extendDecEnv envc envb) enva
        have hih := ih mid right st2 tailEnv env1 (extendDecEnv envc envb)
          enva mn rfl henvTail
        have hih' : Relation.ReflTransGen (smallDeclStepReln enva)
            (st1, .env env1,
              [.cdmod mn (extendDecEnv envc envb)
                (ds ++ [mid] ++ right)])
            (st2, .decl mid,
              [.cdmod mn
                (extendDecEnv (extendDecEnv (extendDecEnv tailEnv env1)
                  envc) envb) right]) := by
          simpa only [extendDecEnv_assoc_hol] using hih
        have hprefix' : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .env envc,
              [.cdmod mn envb ((d :: ds) ++ [mid] ++ right)])
            (st1, .env env1,
              [.cdmod mn (extendDecEnv envc envb)
                (ds ++ [mid] ++ right)]) := by
          simpa only [extra, List.cons_append, List.append_assoc] using hprefix
        exact hprefix'.trans hih'
    | err e =>
        simp only [combineDecResult] at hres
        injection hres with _ hres2
        cases hres2
  · intro benv d ds e st0 st1 hdec
      mid right sm envm envc envb enva mn hres henv
    injection hres with _ hres2
    cases hres2

/-- HOL `decl_step_to_Dmod` (`smallStepPropsScript.sml:1596-1620`).
    Proof-length note: HOL's proof is 16 lines; this port is about 8.2x that,
    counting the wrapper, Aux and shared `smallEvalDec_ctxtWeaken` helper
    (47 lines), because the induction records the cdmod continuation frame
    split and association rewrites explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_to_Dmod" 1596]
theorem declStepToDmod {σ : Type} :
    ∀ (left : List Dec) (mid : Dec) (right : List Dec)
      (env : SemEnv Value) (s : State σ) (sm : State σ)
      (envm : SemEnv Value) (envc envb enva : SemEnv Value) (mn : ModN),
      SmallEvalDecs env s left (sm, .val envm) ∧
        env = extendDecEnv (extendDecEnv envc envb) enva →
      Relation.ReflTransGen (smallDeclStepReln enva)
        (s, .env envc, [.cdmod mn envb (left ++ [mid] ++ right)])
        (sm, .decl mid,
          [.cdmod mn (extendDecEnv (extendDecEnv envm envc) envb) right]) := by
  intro left mid right env s sm envm envc envb enva mn h
  obtain ⟨hdecs, henv⟩ := h
  exact declStepToDmodAux env s left (sm, .val envm) hdecs mid right sm
    envm envc envb enva mn rfl henv

private theorem declStepToDlocalLocalAux {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      SmallEvalDecs env st decs res →
      ∀ (mid : Dec) (right : List Dec) (sm : State σ)
        (envm : SemEnv Value) (envc envb enva : SemEnv Value)
        (gds : List Dec),
        res = (sm, .val envm) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdlocalL envb (decs ++ [mid] ++ right) gds])
          (sm, .decl mid,
            [.cdlocalL (extendDecEnv (extendDecEnv envm envc) envb)
              right gds]) := by
  intro env st decs res hdecs
  refine SmallEvalDecs.rec (σ := σ)
    (motive := fun env st decs res _ =>
      ∀ (mid : Dec) (right : List Dec) (sm : State σ)
        (envm : SemEnv Value) (envc envb enva : SemEnv Value)
        (gds : List Dec),
        res = (sm, .val envm) →
        env = extendDecEnv (extendDecEnv envc envb) enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envc, [.cdlocalL envb (decs ++ [mid] ++ right) gds])
          (sm, .decl mid,
            [.cdlocalL (extendDecEnv (extendDecEnv envm envc) envb)
              right gds]))
    ?_ ?_ ?_ hdecs
  · intro benv st0 mid right sm envm envc envb enva gds hres henv
    injection hres with hst hres2
    injection hres2 with hnew
    rw [← hst, ← hnew]
    have hstep : smallDeclStepReln enva
        (st0, .env envc, [.cdlocalL envb (mid :: right) gds])
        (st0, .decl mid,
          [.cdlocalL (extendDecEnv envc envb) right gds]) := by
      simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
    simpa [extendDecEnv_empty_left_hol, List.append_assoc] using
      Relation.ReflTransGen.single hstep
  · intro benv d ds env1 rTail st0 st1 st2 hdec hrest ih
      mid right sm envm envc envb enva gds hres henv
    cases rTail with
    | val tailEnv =>
        simp only [combineDecResult] at hres
        injection hres with hst hres2
        injection hres2 with hnew
        rw [← hst, ← hnew]
        let extra : DeclCtxt :=
          [.cdlocalL (extendDecEnv envc envb) (ds ++ [mid] ++ right) gds]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv envc envb) enva := by
          simp [extra, collapseEnv]
        have hdecWeaken : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra)
            (st1, .env env1, extra) := by
          have hw := smallEvalDec_ctxtWeaken benv enva st0 d st1 (.val env1)
            extra hdec (hcol.trans henv.symm)
          simpa only using hw
        have hstep0 : smallDeclStepReln enva
            (st0, .env envc,
              [.cdlocalL envb (d :: (ds ++ [mid] ++ right)) gds])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        have hprefix := Relation.ReflTransGen.head hstep0 hdecWeaken
        have henvTail : extendDecEnv env1 benv =
            extendDecEnv (extendDecEnv env1 (extendDecEnv envc envb))
              enva := by
          rw [henv]
          exact extendDecEnv_assoc_hol env1 (extendDecEnv envc envb) enva
        have hih := ih mid right st2 tailEnv env1 (extendDecEnv envc envb)
          enva gds rfl henvTail
        have hih' : Relation.ReflTransGen (smallDeclStepReln enva)
            (st1, .env env1,
              [.cdlocalL (extendDecEnv envc envb)
                (ds ++ [mid] ++ right) gds])
            (st2, .decl mid,
              [.cdlocalL
                (extendDecEnv (extendDecEnv (extendDecEnv tailEnv env1)
                  envc) envb) right gds]) := by
          simpa only [extendDecEnv_assoc_hol] using hih
        have hprefix' : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .env envc,
              [.cdlocalL envb ((d :: ds) ++ [mid] ++ right) gds])
            (st1, .env env1,
              [.cdlocalL (extendDecEnv envc envb)
                (ds ++ [mid] ++ right) gds]) := by
          simpa only [extra, List.cons_append, List.append_assoc] using hprefix
        exact hprefix'.trans hih'
    | err e =>
        simp only [combineDecResult] at hres
        injection hres with _ hres2
        cases hres2
  · intro benv d ds e st0 st1 hdec
      mid right sm envm envc envb enva gds hres henv
    injection hres with _ hres2
    cases hres2

/-- HOL `decl_step_to_Dlocal_local`
    (`smallStepPropsScript.sml:1648-1672`).
    Proof-length note: HOL's proof is 16 lines; this port is about 8.3x that,
    counting the wrapper, Aux and shared `smallEvalDec_ctxtWeaken` helper
    (47 lines), because the induction records the cdlocalL continuation frame
    split and association rewrites explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_to_Dlocal_local" 1648]
theorem declStepToDlocalLocal {σ : Type} :
    ∀ (left : List Dec) (mid : Dec) (right : List Dec)
      (env : SemEnv Value) (s : State σ) (sm : State σ)
      (envm : SemEnv Value) (envc envb enva : SemEnv Value)
      (gds : List Dec),
      SmallEvalDecs env s left (sm, .val envm) ∧
        env = extendDecEnv (extendDecEnv envc envb) enva →
      Relation.ReflTransGen (smallDeclStepReln enva)
        (s, .env envc, [.cdlocalL envb (left ++ [mid] ++ right) gds])
        (sm, .decl mid,
          [.cdlocalL (extendDecEnv (extendDecEnv envm envc) envb)
            right gds]) := by
  intro left mid right env s sm envm envc envb enva gds h
  obtain ⟨hdecs, henv⟩ := h
  exact declStepToDlocalLocalAux env s left (sm, .val envm) hdecs mid right
    sm envm envc envb enva gds rfl henv

private theorem declStepToDlocalGlobalAux {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (decs : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      SmallEvalDecs env st decs res →
      ∀ (mid : Dec) (right : List Dec) (sm : State σ)
        (envm : SemEnv Value) (envd envc envb enva : SemEnv Value),
        res = (sm, .val envm) →
        env = extendDecEnv (extendDecEnv (extendDecEnv envd envc) envb)
          enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envd, [.cdlocalG envb envc (decs ++ [mid] ++ right)])
          (sm, .decl mid,
            [.cdlocalG envb (extendDecEnv (extendDecEnv envm envd) envc)
              right]) := by
  intro env st decs res hdecs
  refine SmallEvalDecs.rec (σ := σ)
    (motive := fun env st decs res _ =>
      ∀ (mid : Dec) (right : List Dec) (sm : State σ)
        (envm : SemEnv Value) (envd envc envb enva : SemEnv Value),
        res = (sm, .val envm) →
        env = extendDecEnv (extendDecEnv (extendDecEnv envd envc) envb)
          enva →
        Relation.ReflTransGen (smallDeclStepReln enva)
          (st, .env envd, [.cdlocalG envb envc (decs ++ [mid] ++ right)])
          (sm, .decl mid,
            [.cdlocalG envb (extendDecEnv (extendDecEnv envm envd) envc)
              right]))
    ?_ ?_ ?_ hdecs
  · intro benv st0 mid right sm envm envd envc envb enva hres henv
    injection hres with hst hres2
    injection hres2 with hnew
    rw [← hst, ← hnew]
    have hstep : smallDeclStepReln enva
        (st0, .env envd, [.cdlocalG envb envc (mid :: right)])
        (st0, .decl mid,
          [.cdlocalG envb (extendDecEnv envd envc) right]) := by
      simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
    simpa [extendDecEnv_empty_left_hol, List.append_assoc] using
      Relation.ReflTransGen.single hstep
  · intro benv d ds env1 rTail st0 st1 st2 hdec hrest ih
      mid right sm envm envd envc envb enva hres henv
    cases rTail with
    | val tailEnv =>
        simp only [combineDecResult] at hres
        injection hres with hst hres2
        injection hres2 with hnew
        rw [← hst, ← hnew]
        let extra : DeclCtxt :=
          [.cdlocalG envb (extendDecEnv envd envc) (ds ++ [mid] ++ right)]
        have hcol : collapseEnv enva extra =
            extendDecEnv (extendDecEnv (extendDecEnv envd envc) envb)
              enva := by
          simp [extra, collapseEnv]
        have hdecWeaken : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .decl d, extra)
            (st1, .env env1, extra) := by
          have hw := smallEvalDec_ctxtWeaken benv enva st0 d st1 (.val env1)
            extra hdec (hcol.trans henv.symm)
          simpa only using hw
        have hstep0 : smallDeclStepReln enva
            (st0, .env envd,
              [.cdlocalG envb envc (d :: (ds ++ [mid] ++ right))])
            (st0, .decl d, extra) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
        have hprefix := Relation.ReflTransGen.head hstep0 hdecWeaken
        have henvTail : extendDecEnv env1 benv =
            extendDecEnv (extendDecEnv (extendDecEnv env1
              (extendDecEnv envd envc)) envb) enva := by
          rw [henv]
          rw [extendDecEnv_assoc_hol env1
            (extendDecEnv (extendDecEnv envd envc) envb) enva]
          rw [extendDecEnv_assoc_hol env1 (extendDecEnv envd envc) envb]
        have hih := ih mid right st2 tailEnv env1 (extendDecEnv envd envc)
          envb enva rfl henvTail
        have hih' : Relation.ReflTransGen (smallDeclStepReln enva)
            (st1, .env env1,
              [.cdlocalG envb (extendDecEnv envd envc)
                (ds ++ [mid] ++ right)])
            (st2, .decl mid,
              [.cdlocalG envb
                (extendDecEnv (extendDecEnv (extendDecEnv tailEnv env1)
                  envd) envc) right]) := by
          simpa only [extendDecEnv_assoc_hol] using hih
        have hprefix' : Relation.ReflTransGen (smallDeclStepReln enva)
            (st0, .env envd,
              [.cdlocalG envb envc ((d :: ds) ++ [mid] ++ right)])
            (st1, .env env1,
              [.cdlocalG envb (extendDecEnv envd envc)
                (ds ++ [mid] ++ right)]) := by
          simpa only [extra, List.cons_append, List.append_assoc] using hprefix
        exact hprefix'.trans hih'
    | err e =>
        simp only [combineDecResult] at hres
        injection hres with _ hres2
        cases hres2
  · intro benv d ds e st0 st1 hdec
      mid right sm envm envd envc envb enva hres henv
    injection hres with _ hres2
    cases hres2

/-- HOL `decl_step_to_Dlocal_global`
    (`smallStepPropsScript.sml:1622-1646`).
    Proof-length note: HOL's proof is 16 lines; this port is about 8.5x that,
    counting the wrapper, Aux and shared `smallEvalDec_ctxtWeaken` helper
    (47 lines), because the induction records the cdlocalG continuation frame
    split and association rewrites explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_to_Dlocal_global" 1622]
theorem declStepToDlocalGlobal {σ : Type} :
    ∀ (left : List Dec) (mid : Dec) (right : List Dec)
      (env : SemEnv Value) (s : State σ) (sm : State σ)
      (envm : SemEnv Value) (envd envc envb enva : SemEnv Value),
      SmallEvalDecs env s left (sm, .val envm) ∧
        env = extendDecEnv (extendDecEnv (extendDecEnv envd envc) envb)
          enva →
      Relation.ReflTransGen (smallDeclStepReln enva)
        (s, .env envd, [.cdlocalG envb envc (left ++ [mid] ++ right)])
        (sm, .decl mid,
          [.cdlocalG envb (extendDecEnv (extendDecEnv envm envd) envc)
            right]) := by
  intro left mid right env s sm envm envd envc envb enva h
  obtain ⟨hdecs, henv⟩ := h
  exact declStepToDlocalGlobalAux env s left (sm, .val envm) hdecs mid right
    sm envm envd envc envb enva rfl henv

private theorem smallDeclStep_clock {σ : Type} (env : SemEnv Value)
    (st : State σ) (dev : DeclEval) (dcs : DeclCtxt) (clk : Nat) :
    smallDeclStep env ({ st with clock := clk }, dev, dcs) =
      match smallDeclStep env (st, dev, dcs) with
      | .dstep (st', dev', dcs') =>
          .dstep ({ st' with clock := clk }, dev', dcs')
      | .dabort a => .dabort a
      | .ddone => .ddone
      | .draise v => .draise v := by
  cases dev with
  | decl d =>
      cases d with
      | dlet locs p e =>
          by_cases hc : (patBindings p).Nodup ∧
              everyExp (oneConCheck (collapseEnv env dcs).c) e
          · simp only [smallDeclStep, ite_eq_left hc]
          · simp only [smallDeclStep, ite_eq_right hc]
      | dletrec locs funs =>
          by_cases hc : (funs.map Prod.fst).Nodup ∧
              funs.all (fun x => everyExp
                (oneConCheck (collapseEnv env dcs).c) x.2.snd)
          · simp only [smallDeclStep, ite_eq_left hc]
          · simp only [smallDeclStep, ite_eq_right hc]
      | dtype locs tds =>
          by_cases hc : tds.all checkDupCtors
          · simp only [smallDeclStep, ite_eq_left hc]
          · simp only [smallDeclStep, ite_eq_right hc]
      | dtabbrev locs tvs n t =>
          simp [smallDeclStep]
      | dexn locs cn ts =>
          simp [smallDeclStep]
      | dmod mn ds =>
          simp [smallDeclStep]
      | dlocal lds gds =>
          simp [smallDeclStep]
      | denv n =>
          cases hdecl : declareEnv st.evalState (collapseEnv env dcs) with
          | none => simp [smallDeclStep, hdecl]
          | some res =>
              rcases res with ⟨x, es'⟩
              simp [smallDeclStep, hdecl]
  | env e =>
      cases dcs with
      | nil => simp [smallDeclStep, smallDeclContinue]
      | cons frame rest =>
          cases frame with
          | cdmod mn env0 ds =>
              cases ds with
              | nil => simp [smallDeclStep, smallDeclContinue]
              | cons d ds => simp [smallDeclStep, smallDeclContinue]
          | cdlocalL lenv lds gds =>
              cases lds with
              | nil => simp [smallDeclStep, smallDeclContinue]
              | cons ld lds => simp [smallDeclStep, smallDeclContinue]
          | cdlocalG lenv genv gds =>
              cases gds with
              | nil => simp [smallDeclStep, smallDeclContinue]
              | cons gd gds => simp [smallDeclStep, smallDeclContinue]
  | expVal env0 ev ec locs p =>
      cases ev with
      | val v =>
          cases ec with
          | nil =>
              by_cases hb : (patBindings p).Nodup
              · cases hp : pmatch (collapseEnv env dcs).c st.refs p v [] with
                | typeError => simp [smallDeclStep, hb, hp]
                | noMatch => simp [smallDeclStep, hb, hp]
                | «match» newVals => simp [smallDeclStep, hb, hp]
              · simp [smallDeclStep, hb]
          | cons frame rest =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .val v, frame :: rest) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs]
              | eabort a => simp [smallDeclStep, hs]
              | estuck => simp [smallDeclStep, hs]
      | exn v =>
          cases ec with
          | nil => simp [smallDeclStep]
          | cons frame rest =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .exn v, frame :: rest) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs]
              | eabort a => simp [smallDeclStep, hs]
              | estuck => simp [smallDeclStep, hs]
      | exp e =>
          cases ec with
          | nil =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .exp e, []) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs]
              | eabort a => simp [smallDeclStep, hs]
              | estuck => simp [smallDeclStep, hs]
          | cons frame rest =>
              cases hs : smallEStep (env0, (st.refs, st.ffi), .exp e,
                  frame :: rest) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs]
              | eabort a => simp [smallDeclStep, hs]
              | estuck => simp [smallDeclStep, hs]

/-- HOL `decl_step_ignore_clock`
    (`smallStepPropsScript.sml:1674-1679`).
    Proof-length note: HOL's proof is 1 line; this port is about 103x that with
    the private `smallDeclStep_clock` declaration-case helper counted, because
    every declaration and expression step clause is reconstructed explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "decl_step_ignore_clock" 1674]
theorem declStepIgnoreClock {σ : Type} (env : SemEnv Value)
    (st : State σ) (dev : DeclEval) (dcs : DeclCtxt)
    (st' : State σ) (dev' : DeclEval) (dcs' : DeclCtxt) (clk : Nat) :
    smallDeclStep env (st, dev, dcs) = .dstep (st', dev', dcs') →
      smallDeclStep env ({ st with clock := clk }, dev, dcs) =
        .dstep ({ st' with clock := clk }, dev', dcs') := by
  intro h
  rw [smallDeclStep_clock env st dev dcs clk, h]

private theorem rtcDeclStepReln_ignoreClock_aux {σ : Type}
    (env : SemEnv Value) (clk : Nat) :
    ∀ (a b : SmallDeclState σ),
      Relation.ReflTransGen (smallDeclStepReln env) a b →
      Relation.ReflTransGen (smallDeclStepReln env)
        ({ a.1 with clock := clk }, a.2.1, a.2.2)
        ({ b.1 with clock := clk }, b.2.1, b.2.2) := by
  intro a b h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail mid last hrtc hstep ih =>
      rcases mid with ⟨stm, devm, dcsm⟩
      rcases last with ⟨stl, devl, dcsl⟩
      exact Relation.ReflTransGen.tail ih
        (declStepIgnoreClock env stm devm dcsm stl devl dcsl clk hstep)

/-- HOL `RTC_decl_step_reln_ignore_clock`
    (`smallStepPropsScript.sml:1681-1692`).
    Proof-length note: HOL's proof is 4 lines; this port is about 2.8x that
    with the private `rtcDeclStepReln_ignoreClock_aux` helper counted (3 own
    lines), because closure induction and endpoint reconstruction are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "RTC_decl_step_reln_ignore_clock" 1681]
theorem rtcDeclStepRelnIgnoreClock {σ : Type} :
    ∀ (env : SemEnv Value) (clk : Nat) (st : State σ) (dev : DeclEval)
      (dcs : DeclCtxt) (st' : State σ) (dev' : DeclEval) (dcs' : DeclCtxt),
      Relation.ReflTransGen (smallDeclStepReln env) (st, dev, dcs)
          (st', dev', dcs') →
        Relation.ReflTransGen (smallDeclStepReln env)
          ({ st with clock := clk }, dev, dcs)
          ({ st' with clock := clk }, dev', dcs') := by
  intro env clk st dev dcs st' dev' dcs' h
  simpa using rtcDeclStepReln_ignoreClock_aux env clk
    (st, dev, dcs) (st', dev', dcs') h

/-- HOL `io_events_mono_e_step`
    (`smallStepPropsScript.sml:1794-1803`).
    Proof-length note: HOL's proof is 5 lines; this port is about 20x that with
    the private step-monotonicity helpers counted, because each expression,
    value and exception step case is discharged explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "io_events_mono_e_step" 1794]
theorem ioEventsMonoEStep {α : Type} (e1 e2 : SmallStepState α) :
    smallEStep e1 = .estep e2 →
      ioEventsMonoHOL e1.2.1.2 e2.2.1.2 := by
  intro h
  rcases e1 with ⟨env1, s1, ev1, cs1⟩
  rcases e2 with ⟨env2, s2, ev2, cs2⟩
  rcases s1 with ⟨st1, ffi1⟩
  rcases s2 with ⟨st2, ffi2⟩
  have hstep : smallEStep (env1, (st1, ffi1), ev1, cs1) =
      .estep (env2, (st2, ffi2), ev2, cs2) := h
  have hmono := smallEStep_ioEventsMono env1 (st1, ffi1) ev1 cs1
    env2 st2 ffi2 ev2 cs2 hstep
  simpa using hmono

private theorem rtcEStepReln_ioEventsMono_aux {α : Type} :
    ∀ (a b : SmallStepState α),
      Relation.ReflTransGen smallEStepReln a b →
      ioEventsMonoHOL a.2.1.2 b.2.1.2 := by
  intro a b h
  induction h with
  | refl => exact ioEventsMonoHOL_refl _
  | @tail mid last hrtc hstep ih =>
      rcases mid with ⟨envm, sm, evm, csm⟩
      rcases last with ⟨envl, sl, evl, csl⟩
      have hm := ioEventsMonoEStep (envm, sm, evm, csm)
        (envl, sl, evl, csl) hstep
      exact ioEventsMonoHOL_trans a.2.1.2 sm.2 sl.2 ⟨ih, hm⟩

/-- HOL `RTC_e_step_reln_io_events_mono`
    (`smallStepPropsScript.sml:1815-1824`).
    Proof-length note: HOL's proof is 4 lines; this port is about 3x that with
    the step-monotonicity helpers counted, because closure induction and
    transitivity are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "RTC_e_step_reln_io_events_mono" 1815]
theorem rtcEStepRelnIoEventsMono {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (ev : ExpValExn) (cs : List SmallCtxt) (env' : SemEnv Value)
      (s' : Store Value × HolFfiState α) (ev' : ExpValExn)
      (cs' : List SmallCtxt),
      Relation.ReflTransGen smallEStepReln (env, s, ev, cs)
          (env', s', ev', cs') →
        ioEventsMonoHOL s.2 s'.2 := by
  intro env s ev cs env' s' ev' cs' h
  simpa using rtcEStepReln_ioEventsMono_aux
    (env, s, ev, cs) (env', s', ev', cs') h

private theorem rtcDeclStepReln_ioEventsMono_aux {α : Type}
    (env : SemEnv Value) :
    ∀ (a b : SmallDeclState α),
      Relation.ReflTransGen (smallDeclStepReln env) a b →
      ioEventsMonoHOL a.1.ffi b.1.ffi := by
  intro a b h
  induction h with
  | refl => exact ioEventsMonoHOL_refl _
  | @tail mid last hrtc hstep ih =>
      rcases mid with ⟨stm, devm, dcsm⟩
      rcases last with ⟨stl, devl, dcsl⟩
      have hm := holIoEventsMonoDeclStep env (stm, devm, dcsm)
        (stl, devl, dcsl) hstep
      exact ioEventsMonoHOL_trans a.1.ffi stm.ffi stl.ffi ⟨ih, hm⟩

/-- HOL `RTC_decl_step_reln_io_events_mono`
    (`smallStepPropsScript.sml:1826-1835`).
    Proof-length note: HOL's proof is 4 lines; this port is about 2.8x that with
    the private declaration-step monotonicity helpers counted, because closure
    induction and transitivity are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "RTC_decl_step_reln_io_events_mono" 1826]
theorem rtcDeclStepRelnIoEventsMono {α : Type} :
    ∀ (env : SemEnv Value) (s s' : SmallDeclState α),
      Relation.ReflTransGen (smallDeclStepReln env) s s' →
        ioEventsMonoHOL s.1.ffi s'.1.ffi := by
  intro env s s' h
  exact rtcDeclStepReln_ioEventsMono_aux env s s' h

/-- HOL `lprefix_chain_RTC_decl_step_reln`
    (`smallStepPropsScript.sml:1837-1844`).
    Proof-length note: HOL's proof is 3 lines, and this port is about 5x that,
    because Lean inducts over the closure and applies the per-step io-event
    monotonicity helper lemmas explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/smallStepPropsScript.sml"
  "lprefix_chain_RTC_decl_step_reln" 1837]
theorem lprefixChainRTCDeclStepReln {α : Type} (env : SemEnv Value)
    (st : SmallDeclState α) :
    HolLList.lprefixChain (fun l : HolLList HolIoEvent =>
      ∃ st' : SmallDeclState α,
        l = HolLList.fromList st'.1.ffi.ioEvents ∧
        Relation.ReflTransGen (smallDeclStepReln env) st st') := by
  intro ll1 ll2 hmem
  rcases hmem with ⟨⟨st1', hll1, hrtc1⟩, ⟨st2', hll2, hrtc2⟩⟩
  rcases rtcDeclStepConfl env st st1' st2' ⟨hrtc1, hrtc2⟩ with
    ⟨_, h12⟩ | ⟨_, h21⟩
  · left
    have hmono := rtcDeclStepRelnIoEventsMono env st1' st2' h12
    have hpref : st1'.1.ffi.ioEvents <+: st2'.1.ffi.ioEvents := hmono.1
    have hlpref := (HolLList.lprefix_fromList _ _).mpr hpref
    rw [hll1, hll2]
    exact hlpref
  · right
    have hmono := rtcDeclStepRelnIoEventsMono env st2' st1' h21
    have hpref : st2'.1.ffi.ioEvents <+: st1'.1.ffi.ioEvents := hmono.1
    have hlpref := (HolLList.lprefix_fromList _ _).mpr hpref
    rw [hll2, hll1]
    exact hlpref

end Flapjack.AltSemantics



