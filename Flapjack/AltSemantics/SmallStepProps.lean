module

public import Flapjack.AltSemantics.SmallStep
public import Flapjack.EvaluateProps
public import Flapjack.EvaluateProps.DoApp
public import Flapjack.SemanticPrimitivesHOL.ApplyProps
public import Flapjack.SemanticPrimitivesHOL.ApplyFfiSame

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
  cases cs with
  | nil => simp [smallContinue] at h
  | cons frame rest =>
      cases frame with
      | mk f env =>
          cases f with
          | craise _ =>
              simp only [smallContinue] at h
              exact estep_ioEventsMono h
          | chandle _ pes =>
              simp only [smallContinue, smallReturn] at h
              exact estep_ioEventsMono h
          | capp op vs u es =>
              cases es with
              | nil =>
                  simp only [smallContinue] at h
                  exact smallApplication_ioEventsMono op env st0 ffi0 (v :: vs)
                    rest env' st' ffi' ev' cs' h
              | cons e es' =>
                  simp only [smallContinue, smallPush] at h
                  exact estep_ioEventsMono h
          | cforce n =>
              cases hd : destThunk [v] st0 with
              | badRef => simp [smallContinue, hd] at h
              | notThunk =>
                  cases hs : storeAssign n (.thunk .evaluated v) st0 with
                  | none => simp [smallContinue, hd, hs] at h
                  | some s' =>
                      simp only [smallContinue, hd, hs, smallReturn] at h
                      exact estep_ioEventsMono h
              | isThunk mode val => simp [smallContinue, hd] at h
          | clog l _ e =>
              cases hl : doLog l v e with
              | none => simp [smallContinue, hl] at h
              | some res =>
                  cases res with
                  | exp e' =>
                      simp only [smallContinue, hl] at h
                      exact estep_ioEventsMono h
                  | val v' =>
                      simp only [smallContinue, hl, smallReturn] at h
                      exact estep_ioEventsMono h
          | cif _ e1 e2 =>
              cases hi : doIf v e1 e2 with
              | none => simp [smallContinue, hi] at h
              | some e =>
                  simp only [smallContinue, hi] at h
                  exact estep_ioEventsMono h
          | cmatCheck _ pes errV =>
              by_cases hp : canPmatchAll env.c st0 (pes.map Prod.fst) v = true
              · simp only [smallContinue, hp, if_true] at h
                exact estep_ioEventsMono h
              · simp [smallContinue, hp] at h
          | cmat _ pes errV =>
              cases pes with
              | nil =>
                  simp only [smallContinue] at h
                  exact estep_ioEventsMono h
              | cons pe restPes =>
                  cases pe with
                  | mk p e =>
                      by_cases hb : (patBindings p).Nodup
                      · simp only [smallContinue, hb, if_true] at h
                        cases hp : pmatch env.c st0 p v [] with
                        | typeError => simp [hp] at h
                        | noMatch =>
                            simp only [hp] at h
                            exact estep_ioEventsMono h
                        | «match» env'' =>
                            simp only [hp] at h
                            exact estep_ioEventsMono h
                      · simp [smallContinue, hb] at h
          | clet n _ e =>
              simp only [smallContinue] at h
              exact estep_ioEventsMono h
          | ccon n vs _ es =>
              cases es with
              | nil =>
                  by_cases hc : doConCheck env.c n (vs.length + 1) = true
                  · simp only [smallContinue, hc, if_true] at h
                    cases hb : buildConv env.c n (v :: vs) with
                    | none => simp [hb] at h
                    | some v' =>
                        simp only [hb, smallReturn] at h
                        exact estep_ioEventsMono h
                  · simp [smallContinue, hc] at h
              | cons e es' =>
                  by_cases hc : doConCheck env.c n
                      (vs.length + 1 + 1 + es'.length) = true
                  · simp only [smallContinue, hc, if_true, smallPush] at h
                    exact estep_ioEventsMono h
                  · simp [smallContinue, hc] at h
          | ctannot _ _ =>
              simp only [smallContinue, smallReturn] at h
              exact estep_ioEventsMono h
          | clannot _ _ =>
              simp only [smallContinue, smallReturn] at h
              exact estep_ioEventsMono h


private theorem smallEStep_ioEventsMono {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (ev : ExpValExn) (cs : List SmallCtxt)
    (env' : SemEnv Value) (st' : Store Value) (ffi' : HolFfiState σ)
    (ev' : ExpValExn) (cs' : List SmallCtxt)
    (h : smallEStep (env, s, ev, cs) = .estep (env', (st', ffi'), ev', cs')) :
    ioEventsMonoHOL s.2 ffi' := by
  rcases s with ⟨st0, ffi0⟩
  change ioEventsMonoHOL ffi0 ffi'
  cases ev with
  | val v =>
      simp only [smallEStep] at h
      exact smallContinue_ioEventsMono (st0, ffi0) v cs env' st' ffi' ev' cs' h
  | exp e =>
      cases e with
      | lit l =>
          simp only [smallEStep, smallReturn] at h
          exact estep_ioEventsMono h
      | raise e =>
          simp only [smallEStep, smallPush] at h
          exact estep_ioEventsMono h
      | handle e pes =>
          simp only [smallEStep, smallPush] at h
          exact estep_ioEventsMono h
      | con n es =>
          by_cases hc : doConCheck env.c n es.length = true
          · cases hr : es.reverse with
            | nil =>
                cases hb : buildConv env.c n [] with
                | none => simp [smallEStep, hc, hr, hb] at h
                | some v =>
                    simp only [smallEStep, hc, hr, hb, smallReturn] at h
                    exact estep_ioEventsMono h
            | cons e es' =>
                simp only [smallEStep, hc, hr, smallPush] at h
                exact estep_ioEventsMono h
          · simp [smallEStep, hc] at h
      | var n =>
          cases hv : nsLookup env.v n with
          | none => simp [smallEStep, hv] at h
          | some v =>
              simp only [smallEStep, hv, smallReturn] at h
              exact estep_ioEventsMono h
      | fn n e =>
          simp only [smallEStep, smallReturn] at h
          exact estep_ioEventsMono h
      | app op es =>
          cases hr : es.reverse with
          | nil =>
              simp only [smallEStep, hr] at h
              exact smallApplication_ioEventsMono op env st0 ffi0 [] cs env'
                st' ffi' ev' cs' h
          | cons e es' =>
              simp only [smallEStep, hr, smallPush] at h
              exact estep_ioEventsMono h
      | log l e1 e2 =>
          simp only [smallEStep, smallPush] at h
          exact estep_ioEventsMono h
      | if_ e1 e2 e3 =>
          simp only [smallEStep, smallPush] at h
          exact estep_ioEventsMono h
      | mat e pes =>
          simp only [smallEStep, smallPush] at h
          exact estep_ioEventsMono h
      | let_ n e1 e2 =>
          simp only [smallEStep, smallPush] at h
          exact estep_ioEventsMono h
      | letrec funs e =>
          by_cases hd : (funs.map Prod.fst).Nodup
          · simp only [smallEStep, hd] at h
            exact estep_ioEventsMono h
          · simp [smallEStep, hd] at h
      | tannot e t =>
          simp only [smallEStep, smallPush] at h
          exact estep_ioEventsMono h
      | lannot e l =>
          simp only [smallEStep, smallPush] at h
          exact estep_ioEventsMono h
  | exn v =>
      cases cs with
      | nil => simp [smallEStep] at h
      | cons frame rest =>
          cases frame with
          | mk f env0 =>
              cases f
              all_goals exact estep_ioEventsMono h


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
  cases dev with
  | decl d =>
      cases d with
      | dlet locs p e =>
          simp only [smallDeclStep] at h
          by_cases hc : (patBindings p).Nodup ∧
              everyExp (oneConCheck (collapseEnv env c).c) e
          · rw [if_pos hc] at h
            exact dstep_ioEventsMono_same h
          · rw [if_neg hc] at h
            simp at h
      | dletrec locs funs =>
          simp only [smallDeclStep] at h
          by_cases hc : (funs.map Prod.fst).Nodup ∧
              funs.all (fun (_, _, z) =>
                everyExp (oneConCheck (collapseEnv env c).c) z)
          · rw [if_pos hc] at h
            exact dstep_ioEventsMono_same h
          · rw [if_neg hc] at h
            simp at h
      | dtype locs tds =>
          simp only [smallDeclStep] at h
          by_cases hc : tds.all checkDupCtors = true
          · rw [if_pos hc] at h
            have hmono := dstep_ioEventsMono_same h
            exact hmono
          · rw [if_neg hc] at h
            simp at h
      | dtabbrev locs tvs n t =>
          simp only [smallDeclStep] at h
          exact dstep_ioEventsMono_same h
      | dexn locs cn ts =>
          simp only [smallDeclStep] at h
          have hmono := dstep_ioEventsMono_same h
          exact hmono
      | dmod mn ds =>
          simp only [smallDeclStep] at h
          exact dstep_ioEventsMono_same h
      | dlocal lds gds =>
          simp only [smallDeclStep] at h
          exact dstep_ioEventsMono_same h
      | denv n =>
          simp only [smallDeclStep] at h
          cases hdecl : declareEnv st.evalState (collapseEnv env c) with
          | none => simp [hdecl] at h
          | some res =>
              rcases res with ⟨x, es'⟩
              simp only [hdecl] at h
              have hmono := dstep_ioEventsMono_same h
              exact hmono
  | env env' =>
      simp only [smallDeclStep] at h
      exact smallDeclContinue_ioEventsMono env' st c st2 dev2 c2 h
  | expVal env0 ev ec locs p =>
      cases ev with
      | val v =>
          cases ec with
          | nil =>
              simp only [smallDeclStep] at h
              by_cases hc : (patBindings p).Nodup
              · simp only [hc, if_true] at h
                cases hp : pmatch (collapseEnv env c).c st.refs p v [] with
                | typeError => simp [hp] at h
                | noMatch => simp [hp] at h
                | «match» newVals =>
                    simp only [hp] at h
                    exact dstep_ioEventsMono_same h
              · simp [hc] at h
          | cons e es =>
              simp only [smallDeclStep] at h
              exact smallDeclStep_expVal_rest_ioEventsMono env0 st
                (.val v) (e :: es) locs p c st2 dev2 c2 h
      | exn v =>
          cases ec with
          | nil =>
              simp only [smallDeclStep] at h
              simp at h
          | cons e es =>
              simp only [smallDeclStep] at h
              exact smallDeclStep_expVal_rest_ioEventsMono env0 st
                (.exn v) (e :: es) locs p c st2 dev2 c2 h
      | exp e =>
          cases ec with
          | nil =>
              simp only [smallDeclStep] at h
              exact smallDeclStep_expVal_rest_ioEventsMono env0 st
                (.exp e) [] locs p c st2 dev2 c2 h
          | cons e' es =>
              simp only [smallDeclStep] at h
              exact smallDeclStep_expVal_rest_ioEventsMono env0 st
                (.exp e) (e' :: es) locs p c st2 dev2 c2 h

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

end Flapjack.AltSemantics



