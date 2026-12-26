module

public import Flapjack.AltSemantics.BigSmallEquiv.Basic
public import Flapjack.AltSemantics.BigSmallInvariants
public import Flapjack.AltSemantics.BigStepProps
public import Flapjack.AltSemantics.SmallStepProps
public import Flapjack.AltSemantics.BigClock
public import Flapjack.AltSemantics.FunBigStepEquiv
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigSmallEquivScript`: big-step and small-step equivalence, expression case

Counterpart of `big_exp_to_small_exp` in
`cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

private theorem smallEvalOfValRtc {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (c : List SmallCtxt) (s' : Store Value × HolFfiState σ) (v : Value)
    (env' : SemEnv Value)
    (h : Relation.ReflTransGen smallEStepReln (env, s, .exp e, c)
      (env', s', .val v, [])) :
    smallEval env s e c (s', .val v) := by
  simp only [smallEval]
  exact ⟨env', h⟩

private theorem smallEvalOfRaiseRtc {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (c : List SmallCtxt) (s' : Store Value × HolFfiState σ) (v : Value)
    (env' : SemEnv Value)
    (h : Relation.ReflTransGen smallEStepReln (env, s, .exp e, c)
      (env', s', .exn v, [])) :
    smallEval env s e c (s', .err (.raise v)) := by
  simp only [smallEval]
  exact ⟨env', h⟩

private theorem smallEvalOfAbortRtc {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (c : List SmallCtxt) (s' : Store Value × HolFfiState σ)
    (a : Abort) (env' : SemEnv Value) (e' : ExpValExn)
    (c' : List SmallCtxt)
    (h : Relation.ReflTransGen smallEStepReln (env, s, .exp e, c)
      (env', s', e', c'))
    (hstep : smallEStep (env', s', e', c') = .eabort a) :
    smallEval env s e c (s', .err (.abort a)) := by
  simp only [smallEval]
  exact ⟨env', e', c', h, hstep⟩

private theorem smallEvalValFrame {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (s' : Store Value × HolFfiState σ) (v : Value) (frame : SmallCtxt)
    (env2 : SemEnv Value) (s2 : Store Value × HolFfiState σ) (v2 : Value)
    (h : smallEval env s e [] (s', .val v))
    (hstep : ∀ (env' : SemEnv Value),
      smallEStep (env', s', .val v, [frame]) =
        .estep (env2, s2, .val v2, [])) :
    smallEval env s e [frame] (s2, .val v2) := by
  simp only [smallEval] at h ⊢
  rcases h with ⟨env', hrtc⟩
  have hlift := eStepAddCtxt s env (.exp e) [] s' env' (.val v) []
    [frame] hrtc
  exact ⟨env2, Relation.ReflTransGen.tail hlift (hstep env')⟩

private theorem smallEvalRaiseFrame {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (s' : Store Value × HolFfiState σ) (v : Value) (frame : SmallCtxt)
    (s2 : Store Value × HolFfiState σ) (v2 : Value)
    (h : smallEval env s e [] (s', .err (.raise v)))
    (hstep : ∀ (env' : SemEnv Value),
      smallEStep (env', s', .exn v, [frame]) =
        .estep (env', s2, .exn v2, [])) :
    smallEval env s e [frame] (s2, .err (.raise v2)) := by
  simp only [smallEval] at h ⊢
  rcases h with ⟨env', hrtc⟩
  have hlift := eStepAddCtxt s env (.exp e) [] s' env' (.exn v) []
    [frame] hrtc
  exact ⟨env', Relation.ReflTransGen.tail hlift (hstep env')⟩

private theorem smallEvalAbortFrame {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (s' : Store Value × HolFfiState σ) (a : Abort) (frame : SmallCtxt)
    (h : smallEval env s e [] (s', .err (.abort a))) :
    smallEval env s e [frame] (s', .err (.abort a)) := by
  simp only [smallEval] at h ⊢
  rcases h with ⟨env', e', c', hrtc, hstep⟩
  have hlift := eStepAddCtxt s env (.exp e) [] s' env' e' c' [frame] hrtc
  have hstep' := eSingleErrorAddCtxtOptimise env' s' e' c' [frame] a hstep
  exact ⟨env', e', c' ++ [frame], hlift, hstep'⟩

private theorem smallEvalCraiseVal {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (s' : Store Value × HolFfiState σ) (v : Value)
    (h : smallEval env s e [] (s', .val v)) :
    smallEval env s e [((.craise ()), env)] (s', .err (.raise v)) := by
  simp only [smallEval] at h ⊢
  rcases h with ⟨env', hrtc⟩
  have hlift := eStepAddCtxt s env (.exp e) [] s' env' (.val v) []
    [((.craise ()), env)] hrtc
  have hstep : smallEStepReln (env', s', .val v, [((.craise ()), env)])
      (env, s', .exn v, []) := by
    simp [smallEStepReln, smallEStep, smallContinue]
  exact ⟨env, Relation.ReflTransGen.tail hlift hstep⟩

private theorem smallEvalOfPrefixAlt {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (c : List SmallCtxt) (env1 : SemEnv Value)
    (s1 : Store Value × HolFfiState σ) (ev1 : ExpValExn)
    (c1 : List SmallCtxt) (r : (Store Value × HolFfiState σ) × Result Value Value)
    (hpre : Relation.ReflTransGen smallEStepReln (env, s, .exp e, c)
      (env1, s1, ev1, c1))
    (halt : altSmallEval env1 s1 ev1 c1 r) :
    smallEval env s e c r := by
  rcases r with ⟨s2, res⟩
  cases res with
  | val v =>
      simp only [altSmallEval] at halt
      rcases halt with ⟨env2, hrtc⟩
      exact smallEvalOfValRtc env s e c s2 v env2
        (Relation.ReflTransGen.trans hpre hrtc)
  | err err =>
      cases err with
      | raise v =>
          simp only [altSmallEval] at halt
          rcases halt with ⟨env2, hrtc⟩
          exact smallEvalOfRaiseRtc env s e c s2 v env2
            (Relation.ReflTransGen.trans hpre hrtc)
      | abort a =>
          simp only [altSmallEval] at halt
          rcases halt with ⟨env2, e2, c2, hrtc, hstep⟩
          exact smallEvalOfAbortRtc env s e c s2 a env2 e2 c2
            (Relation.ReflTransGen.trans hpre hrtc) hstep

private theorem altSmallEvalOfSmallEval {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (c : List SmallCtxt) (r : (Store Value × HolFfiState σ) × Result Value Value)
    (h : smallEval env s e c r) : altSmallEval env s (.exp e) c r := by
  rcases r with ⟨s', res⟩
  cases res with
  | val v => simpa only [altSmallEval, smallEval] using h
  | err err =>
      cases err with
      | raise v => simpa only [altSmallEval, smallEval] using h
      | abort a => simpa only [altSmallEval, smallEval] using h

private theorem smallEvalValAbortFrame {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (s' : Store Value × HolFfiState σ) (v : Value) (frame : SmallCtxt)
    (a : Abort)
    (h : smallEval env s e [] (s', .val v))
    (hstep : ∀ (env' : SemEnv Value),
      smallEStep (env', s', .val v, [frame]) = .eabort a) :
    smallEval env s e [frame] (s', .err (.abort a)) := by
  simp only [smallEval] at h ⊢
  rcases h with ⟨env', hrtc⟩
  have hlift := eStepAddCtxt s env (.exp e) [] s' env' (.val v) []
    [frame] hrtc
  exact ⟨env', .val v, [frame], hlift, hstep env'⟩

private theorem smallEvalValStep {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (s' : Store Value × HolFfiState σ) (v : Value) (frame : SmallCtxt)
    (env2 : SemEnv Value) (s2 : Store Value × HolFfiState σ)
    (ev2 : ExpValExn) (c2 : List SmallCtxt)
    (r : (Store Value × HolFfiState σ) × Result Value Value)
    (h : smallEval env s e [] (s', .val v))
    (hstep : ∀ (env' : SemEnv Value),
      smallEStep (env', s', .val v, [frame]) =
        .estep (env2, s2, ev2, c2))
    (hnext : altSmallEval env2 s2 ev2 c2 r) :
    smallEval env s e [frame] r := by
  simp only [smallEval] at h
  rcases h with ⟨env', hrtc⟩
  have hlift := eStepAddCtxt s env (.exp e) [] s' env' (.val v) []
    [frame] hrtc
  have hpre : Relation.ReflTransGen smallEStepReln
      (env, s, .exp e, [frame]) (env2, s2, ev2, c2) :=
    Relation.ReflTransGen.tail hlift (hstep env')
  exact smallEvalOfPrefixAlt env s e [frame] env2 s2 ev2 c2 r hpre hnext

private theorem smallEvalRaiseTrans {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (s' : Store Value × HolFfiState σ) (v : Value) (frame : SmallCtxt)
    (s2 : Store Value × HolFfiState σ) (ev2 : ExpValExn)
    (c2 : List SmallCtxt)
    (h : smallEval env s e [] (s', .err (.raise v)))
    (hstep : ∀ (env' : SemEnv Value),
      smallEStep (env', s', .exn v, [frame]) =
        .estep (env', s2, ev2, c2)) :
    ∃ env', Relation.ReflTransGen smallEStepReln
      (env, s, .exp e, [frame]) (env', s2, ev2, c2) := by
  simp only [smallEval] at h
  rcases h with ⟨env', hrtc⟩
  have hlift := eStepAddCtxt s env (.exp e) [] s' env' (.exn v) []
    [frame] hrtc
  exact ⟨env', Relation.ReflTransGen.tail hlift (hstep env')⟩

private theorem smallEvalListAppRTC {σ : Type} (env : SemEnv Value)
    (op : Op) :
    ∀ (left : List AstHOL.Exp) (e : AstHOL.Exp)
      (s sm : Store Value × HolFfiState σ) (vals : List Value),
      SmallEvalList env s (e :: left) (sm, .val vals) →
      ∀ (vs : List Value),
        ∃ (env' : SemEnv Value) (vlast : Value) (valsInit : List Value),
          vals = valsInit ++ [vlast] ∧
          Relation.ReflTransGen smallEStepReln
            (env, s, .exp e, [(.capp op vs () left, env)])
            (env', sm, .val vlast,
              [(.capp op (valsInit.reverse ++ vs) () [], env)]) := by
  intro left
  induction left with
  | nil =>
      intro e s sm vals h vs
      cases h with
      | @consVal s1 envc ec esc v0 valsTail s2c s3c env'c hstep htail =>
          cases htail
          let frame : SmallCtxt := ((.capp op vs () []), env)
          have hlift := eStepAddCtxt s env (.exp e) [] sm env'c (.val v0)
            [] [frame] hstep
          refine ⟨env'c, v0, [], ?_, ?_⟩
          · simp
          · simpa [frame] using hlift
  | cons l ls ih =>
      intro e s sm vals h vs
      cases h with
      | @consVal s1 envc ec esc v0 valsTail s2c s3c env'c hstep htail =>
          rcases ih l s2c sm valsTail htail (v0 :: vs) with
            ⟨env2, vlast, valsInitTail, hvalsTail, hrtcTail⟩
          let frame0 : SmallCtxt :=
            ((.capp op vs () (l :: ls)), env)
          let frame1 : SmallCtxt :=
            ((.capp op (v0 :: vs) () ls), env)
          have hlift := eStepAddCtxt s env (.exp e) [] s2c env'c (.val v0)
            [] [frame0] hstep
          have hstepVal : smallEStepReln (env'c, s2c, .val v0, [frame0])
              (env, s2c, .exp l, [frame1]) := by
            simp [smallEStepReln, smallEStep, smallContinue, smallPush,
              frame0, frame1]
          have hrtc1 := Relation.ReflTransGen.tail hlift hstepVal
          have hrtc := Relation.ReflTransGen.trans hrtc1 hrtcTail
          refine ⟨env2, vlast, v0 :: valsInitTail, ?_, ?_⟩
          · rw [hvalsTail]
            simp [List.cons_append]
          · simpa [List.reverse_cons, List.append_assoc] using hrtc

private theorem smallEvalListAppValRTC {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (op : Op) (es : List AstHOL.Exp)
    (sm : Store Value × HolFfiState σ) (vs : List Value)
    (h : SmallEvalList env s es.reverse (sm, .val vs)) :
    ∃ (env' : SemEnv Value) (ev : ExpValExn) (c' : List SmallCtxt),
      Relation.ReflTransGen smallEStepReln
        (env, s, .exp (.app op es), []) (env', sm, ev, c') ∧
      smallEStep (env', sm, ev, c') =
        smallApplication op env sm vs.reverse [] := by
  rcases listEndCase es with hnil | ⟨e, es', hes⟩
  · subst hnil
    cases h
    refine ⟨env, .exp (.app op []), [], Relation.ReflTransGen.refl, ?_⟩
    simp [smallEStep, smallApplication]
  · subst hes
    have hrev : (es' ++ [e]).reverse = e :: es'.reverse := by
      simp [List.reverse_append]
    have h' : SmallEvalList env s (e :: es'.reverse) (sm, .val vs) := by
      simpa [hrev] using h
    rcases smallEvalListAppRTC env op es'.reverse e s sm vs h' [] with
      ⟨env', vlast, valsInit, hvs, hrtc⟩
    simp only [List.append_nil] at hrtc
    let frame : SmallCtxt := ((.capp op [] () es'.reverse), env)
    have hstep0 : smallEStepReln
        (env, s, .exp (.app op (es' ++ [e])), [])
        (env, s, .exp e, [frame]) := by
      simp [smallEStepReln, smallEStep, smallPush, frame, hrev]
    have hpre := Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single hstep0) hrtc
    refine ⟨env', .val vlast,
      [((.capp op valsInit.reverse () []), env)], hpre, ?_⟩
    simp [smallEStep, smallContinue, hvs, List.reverse_append]

private theorem altSmallEval_val_nil {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (v : Value) :
    altSmallEval env s (.val v) [] (s, .val v) := by
  simp only [altSmallEval]
  exact ⟨env, Relation.ReflTransGen.refl⟩

private theorem altSmallEval_exn_nil {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (v : Value) :
    altSmallEval env s (.exn v) [] (s, .err (.raise v)) := by
  simp only [altSmallEval]
  exact ⟨env, Relation.ReflTransGen.refl⟩

private theorem smallEvalAppOfEstep {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (op : Op) (es : List AstHOL.Exp)
    (sm : Store Value × HolFfiState σ) (vs : List Value)
    (hlist : SmallEvalList env s es.reverse (sm, .val vs))
    (env2 : SemEnv Value) (sm2 : Store Value × HolFfiState σ)
    (ev2 : ExpValExn) (c2 : List SmallCtxt)
    (r : (Store Value × HolFfiState σ) × Result Value Value)
    (happ : smallApplication op env sm vs.reverse [] =
      .estep (env2, sm2, ev2, c2))
    (hnext : altSmallEval env2 sm2 ev2 c2 r) :
    smallEval env s (.app op es) [] r := by
  rcases smallEvalListAppValRTC env s op es sm vs hlist with
    ⟨envA, evA, cA, hpre, hstep⟩
  have hstep' : smallEStep (envA, sm, evA, cA) =
      .estep (env2, sm2, ev2, c2) := by
    rw [hstep, happ]
  have hrtc := Relation.ReflTransGen.tail hpre hstep'
  exact smallEvalOfPrefixAlt env s (.app op es) [] env2 sm2 ev2 c2 r
    hrtc hnext

private theorem smallEvalAppOfAbort {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (op : Op) (es : List AstHOL.Exp)
    (sm : Store Value × HolFfiState σ) (vs : List Value)
    (hlist : SmallEvalList env s es.reverse (sm, .val vs))
    (a : Abort)
    (happ : smallApplication op env sm vs.reverse [] = .eabort a) :
    smallEval env s (.app op es) [] (sm, .err (.abort a)) := by
  rcases smallEvalListAppValRTC env s op es sm vs hlist with
    ⟨envA, evA, cA, hpre, hstep⟩
  have hstep' : smallEStep (envA, sm, evA, cA) = .eabort a := by
    rw [hstep, happ]
  exact smallEvalOfAbortRtc env s (.app op es) [] sm a envA evA cA
    hpre hstep'

private theorem smallEvalAppSnocErr {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (op : Op)
    (e : AstHOL.Exp) (es' : List AstHOL.Exp)
    (sm : Store Value × HolFfiState σ) (err : ErrorResult Value)
    (h : SmallEvalList env s (e :: es'.reverse) (sm, .err err)) :
    smallEval env s (.app op (es' ++ [e])) [] (sm, .err err) := by
  let frame : SmallCtxt := ((.capp op [] () es'.reverse), env)
  have hnot : ∀ x ∈ [frame], ¬ ∃ (pes : List (Pat × AstHOL.Exp))
      (env' : SemEnv Value), x = (.chandle () pes, env') := by
    intro x hx hex
    simp only [List.mem_singleton] at hx
    subst hx
    rcases hex with ⟨pes, env', heq⟩
    simp [frame] at heq
  have hrev : (es' ++ [e]).reverse = e :: es'.reverse := by
    simp [List.reverse_append]
  have hstep0 : smallEStepReln
      (env, s, .exp (.app op (es' ++ [e])), [])
      (env, s, .exp e, [frame]) := by
    simp [smallEStepReln, smallEStep, smallPush, frame, hrev]
  have hsmall : smallEval env s e [frame] (sm, .err err) := by
    cases err with
    | raise err_v =>
        cases h with
        | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstepHead =>
            have hhead : smallEval env s e [] (sm, .err (.raise err_v)) :=
              smallEvalOfRaiseRtc env s e [] sm err_v env'c hstepHead
            have hl := smallEvalErrAddCtxtOriginal s env e [] (.raise err_v)
              [frame] sm hnot hhead
            simpa using hl
        | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc
            hstepHead htail =>
            have hheadLift := eStepAddCtxt s env (.exp e) [] s2c env'c
              (.val vc) [] [frame] hstepHead
            rcases smallEvalListAppError env s2c es'.reverse
                (sm, .err (.raise err_v)) htail sm err_v rfl op env'c vc [] with
              ⟨env2, hrtcTail⟩
            have hrtc := Relation.ReflTransGen.trans hheadLift hrtcTail
            exact smallEvalOfRaiseRtc env s e [frame] sm err_v env2 hrtc
    | abort a =>
        cases h with
        | @consAbortStep ac s1c envc ec esc e' c' env'c s3c
            hstepHead habortHead =>
            have hlift := eStepAddCtxt s env (.exp e) [] sm env'c e' c'
              [frame] hstepHead
            have hstep' := eSingleErrorAddCtxtOptimise env'c sm e' c'
              [frame] a habortHead
            exact smallEvalOfAbortRtc env s e [frame] sm a env'c e'
              (c' ++ [frame]) hlift hstep'
        | @consAbortTail ac s1c envc ec esc env'c s2c vc s3c
            hstepHead htail =>
            have hheadLift := eStepAddCtxt s env (.exp e) [] s2c env'c
              (.val vc) [] [frame] hstepHead
            rcases smallEvalListAppTypeError env s2c es'.reverse
                (sm, .err (.abort a)) htail sm () a rfl op env'c vc [] with
              ⟨env2, e2, c2, hrtcTail, habort⟩
            have hrtc := Relation.ReflTransGen.trans hheadLift hrtcTail
            exact smallEvalOfAbortRtc env s e [frame] sm a env2 e2 c2
              hrtc habort
  have hprefix := Relation.ReflTransGen.single hstep0
  exact smallEvalPrefix (α := σ) (β := Unit) s env
    (.app op (es' ++ [e])) [] () s env e [frame] (sm, .err err)
    ⟨hprefix, hsmall⟩

private theorem smallEvalAppOfListErr {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (op : Op) (es : List AstHOL.Exp)
    (sm : Store Value × HolFfiState σ) (err : ErrorResult Value)
    (h : SmallEvalList env s es.reverse (sm, .err err)) :
    smallEval env s (.app op es) [] (sm, .err err) := by
  rcases listEndCase es with hnil | ⟨e, es', hes⟩
  · subst hnil
    simp only [List.reverse_nil] at h
    cases h
  · subst hes
    have h' : SmallEvalList env s (e :: es'.reverse) (sm, .err err) := by
      simpa [List.reverse_append] using h
    exact smallEvalAppSnocErr env s op e es' sm err h'

private theorem destThunk_badRef_eq_loc {values : List Value} {store : Store Value}
    (h : destThunk values store = .badRef) :
    ∃ (b : Bool) (n : Nat), values = [.loc b n] := by
  cases values with
  | nil => simp [destThunk] at h
  | cons x xs =>
      cases xs with
      | nil =>
          cases x with
          | loc b n => exact ⟨b, n, rfl⟩
          | litv _ => simp [destThunk] at h
          | conv _ _ => simp [destThunk] at h
          | closure _ _ _ => simp [destThunk] at h
          | recclosure _ _ _ => simp [destThunk] at h
          | vectorv _ => simp [destThunk] at h
          | env _ _ => simp [destThunk] at h
      | cons _ _ => simp [destThunk] at h

private theorem destThunk_isThunk_eq_loc {values : List Value} {store : Store Value}
    {mode : ThunkMode} {v : Value}
    (h : destThunk values store = .isThunk mode v) :
    ∃ n, values = [.loc false n] := by
  cases values with
  | nil => simp [destThunk] at h
  | cons x xs =>
      cases xs with
      | nil =>
          cases x with
          | loc b n =>
              cases hb : b with
              | false => exact ⟨n, rfl⟩
              | true =>
                  cases hs : storeLookup n store with
                  | none => simp [destThunk, hs] at h
                  | some sv =>
                      cases sv with
                      | refv _ => simp [destThunk, hs] at h
                      | w8array _ => simp [destThunk, hs] at h
                      | varray _ => simp [destThunk, hs] at h
                      | thunk _ _ => simp [destThunk, hs, hb] at h
          | litv _ => simp [destThunk] at h
          | conv _ _ => simp [destThunk] at h
          | closure _ _ _ => simp [destThunk] at h
          | recclosure _ _ _ => simp [destThunk] at h
          | vectorv _ => simp [destThunk] at h
          | env _ _ => simp [destThunk] at h
      | cons _ _ => simp [destThunk] at h

private theorem smallApplication_force_badRef {σ : Type} (op : Op)
    (env : SemEnv Value) (s : Store Value × HolFfiState σ) (values : List Value)
    (hget : getOpClass op = .force)
    (h : destThunk values s.1 = .badRef) :
    smallApplication op env s values [] = .eabort .typeError := by
  rcases destThunk_badRef_eq_loc h with ⟨b, n, rfl⟩
  simp [smallApplication, hget, h]

private theorem smallApplication_force_notThunk {σ : Type} (op : Op)
    (env : SemEnv Value) (s : Store Value × HolFfiState σ) (values : List Value)
    (hget : getOpClass op = .force)
    (h : destThunk values s.1 = .notThunk) :
    smallApplication op env s values [] = .eabort .typeError := by
  cases values with
  | nil => simp [smallApplication, hget]
  | cons x xs =>
      cases xs with
      | nil =>
          cases x with
          | loc b n =>
              have h' : destThunk [.loc b n] s.1 = .notThunk := h
              simp [smallApplication, hget, h']
          | litv _ => simp [smallApplication, hget]
          | conv _ _ => simp [smallApplication, hget]
          | closure _ _ _ => simp [smallApplication, hget]
          | recclosure _ _ _ => simp [smallApplication, hget]
          | vectorv _ => simp [smallApplication, hget]
          | env _ _ => simp [smallApplication, hget]
      | cons _ _ => simp [smallApplication, hget]

private theorem smallApplication_force_evaluated {σ : Type} (op : Op)
    (env : SemEnv Value) (s : Store Value × HolFfiState σ) (values : List Value)
    (v : Value) (hget : getOpClass op = .force)
    (h : destThunk values s.1 = .isThunk .evaluated v) :
    smallApplication op env s values [] = .estep (env, s, .val v, []) := by
  rcases destThunk_isThunk_eq_loc h with ⟨n, rfl⟩
  simp [smallApplication, hget, h]

private theorem smallApplication_force_notEvaluated {σ : Type} (op : Op)
    (env : SemEnv Value) (s : Store Value × HolFfiState σ) (values : List Value)
    (f : Value) (hget : getOpClass op = .force)
    (h : destThunk values s.1 = .isThunk .notEvaluated f) :
    ∃ n, values = [.loc false n] ∧
      smallApplication op env s values [] =
        .estep (env, s, .val f,
          ((.capp .opapp [.conv none []] () [], env) ::
            ((.cforce n, env) :: []))) := by
  rcases destThunk_isThunk_eq_loc h with ⟨n, rfl⟩
  refine ⟨n, rfl, ?_⟩
  simp [smallApplication, hget, h]

private theorem smallEStep_val_cforce_abort {σ : Type}
    (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (v : Value) (n : Nat)
    (hupdate : updateThunk [.loc false n] s.1 [v] = none) :
    smallEStep (env, s, .val v, [(.cforce n, env)]) = .eabort .typeError := by
  simp only [smallEStep]
  unfold updateThunk at hupdate
  dsimp only at hupdate
  cases hd : destThunk [v] s.1 with
  | badRef => simp [smallContinue, hd]
  | isThunk m w => simp [smallContinue, hd]
  | notThunk =>
      simp only [hd] at hupdate
      simp [smallContinue, hd, hupdate]

private theorem smallEStep_val_cforce_some {σ : Type}
    (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (v : Value) (n : Nat) (refs : Store Value)
    (hupdate : updateThunk [.loc false n] s.1 [v] = some refs) :
    smallEStep (env, s, .val v, [(.cforce n, env)]) =
      .estep (env, (refs, s.2), .val v, []) := by
  simp only [smallEStep]
  unfold updateThunk at hupdate
  dsimp only at hupdate
  cases hd : destThunk [v] s.1 with
  | badRef => simp [hd] at hupdate
  | isThunk m w => simp [hd] at hupdate
  | notThunk =>
      simp only [hd] at hupdate
      simp [smallContinue, hd, hupdate, smallReturn]

private theorem bigExpToSmallExpExpr {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value),
      BigStepEvaluate ck env s e r → ck = false →
        smallEval env (toSmallSt s) e [] (toSmallRes r) := by
  intro ck env s e r h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r _ => ck = false →
      smallEval env (toSmallSt s) e [] (toSmallRes r))
    (motive_2 := fun ck env s es r _ => ck = false →
      SmallEvalList env (toSmallSt s) es (toSmallRes r))
    (motive_3 := fun ck env s v pes err_v r _ => ck = false →
      SmallEvalMatch env (toSmallSt s) v pes err_v (toSmallRes r))
  case t => exact h
  case lit =>
      intro ck env l s hck
      subst ck
      have hstep : smallEStepReln (env, toSmallSt s, .exp (.lit l), [])
          (env, toSmallSt s, .val (.litv l), []) := by
        simp [smallEStepReln, smallEStep, smallReturn]
      exact smallEvalOfValRtc env (toSmallSt s) (.lit l) [] (toSmallSt s)
        (.litv l) env (Relation.ReflTransGen.single hstep)
  case raiseRval =>
      intro ck env e s1 s2 v heval ih hck
      subst ck
      have ih' := ih rfl
      have hstep := smallEvalCraiseVal env (toSmallSt s1) e
        (toSmallSt s2) v ih'
      simpa [toSmallRes, toSmallSt] using
        (smallEvalRaise (α := σ) (β := Unit) (γ := Unit)
          (toSmallSt s1) env () e () [] (toSmallSt s2, .err (.raise v))).mpr
          hstep
  case raiseRerr =>
      intro ck env e s1 s2 err heval ih hck
      subst ck
      have ih' := ih rfl
      have hadd := smallEvalErrAddCtxt (σ := σ) (toSmallSt s1) env e
        [] err [((.craise ()), env)] (toSmallSt s2) ⟨?_, ih'⟩
      · simpa [toSmallRes, toSmallSt] using
          (smallEvalRaise (α := σ) (β := Unit) (γ := Unit)
            (toSmallSt s1) env () e () [] (toSmallSt s2, .err err)).mpr hadd
      · intro x hx pes env' heq
        simp only [List.mem_singleton] at hx
        rw [hx] at heq
        cases heq
  case handleRval =>
      intro ck env e pes s1 s2 v heval ih hck
      subst ck
      have ih' := ih rfl
      have hframe := smallEvalValFrame env (toSmallSt s1) e (toSmallSt s2) v
        ((.chandle () pes), env) env (toSmallSt s2) v ih' (by
          intro env'
          simp [smallEStep, smallContinue, smallReturn])
      simpa [toSmallRes, toSmallSt] using
        (smallEvalHandle (α := σ) (β := Unit) env (toSmallSt s1) () e pes
          [] (toSmallSt s2, .val v)).mpr hframe
  case handleAbort =>
      intro ck env e pes s1 s2 a heval ih hck
      subst ck
      have ih' := ih rfl
      have hframe := smallEvalAbortFrame env (toSmallSt s1) e
        (toSmallSt s2) a ((.chandle () pes), env) ih'
      simpa [toSmallRes, toSmallSt] using
        (smallEvalHandle (α := σ) (β := Unit) env (toSmallSt s1) () e pes
          [] (toSmallSt s2, .err (.abort a))).mpr hframe
  case conBadCheck =>
      intro ck env cn es s hcheck hck
      subst ck
      exact smallEvalOfAbortRtc env (toSmallSt s) (.con cn es) []
        (toSmallSt s) .typeError env (.exp (.con cn es)) []
        Relation.ReflTransGen.refl (by simp [smallEStep, hcheck])
  case varSome =>
      intro ck env n v s hlookup hck
      subst ck
      have hstep : smallEStepReln (env, toSmallSt s, .exp (.var n), [])
          (env, toSmallSt s, .val v, []) := by
        simp [smallEStepReln, smallEStep, smallReturn, hlookup]
      exact smallEvalOfValRtc env (toSmallSt s) (.var n) [] (toSmallSt s)
        v env (Relation.ReflTransGen.single hstep)
  case varNone =>
      intro ck env n s hlookup hck
      subst ck
      exact smallEvalOfAbortRtc env (toSmallSt s) (.var n) []
        (toSmallSt s) .typeError env (.exp (.var n)) []
        Relation.ReflTransGen.refl (by simp [smallEStep, hlookup])
  case fn =>
      intro ck env n body s hck
      subst ck
      have hstep : smallEStepReln (env, toSmallSt s, .exp (.fn n body), [])
          (env, toSmallSt s, .val (.closure env n body), []) := by
        simp [smallEStepReln, smallEStep, smallReturn]
      exact smallEvalOfValRtc env (toSmallSt s) (.fn n body) [] (toSmallSt s)
        (.closure env n body) env (Relation.ReflTransGen.single hstep)
  case letrecOk =>
      intro ck env funs body bv s hdistinct heval ih hck
      subst ck
      have ih' := ih rfl
      simpa [toSmallRes, toSmallSt] using
        (smallEvalLetrec (α := Unit) (β := Unit) (γ := σ) () () env
          (toSmallSt s) funs body [] (toSmallRes bv) hdistinct).mpr ih'
  case letrecBad =>
      intro ck env funs body s hdistinct hck
      subst ck
      exact smallEvalOfAbortRtc env (toSmallSt s) (.letrec funs body) []
        (toSmallSt s) .typeError env (.exp (.letrec funs body)) []
        Relation.ReflTransGen.refl (by simp [smallEStep, hdistinct])
  case tannot =>
      intro ck env e t s bv heval ih hck
      subst ck
      have ih' := ih rfl
      have hframe : smallEval env (toSmallSt s) e [((.ctannot () t), env)]
          (toSmallSt bv.1, bv.2) := by
        rcases bv with ⟨s', res⟩
        cases res with
        | val v =>
            exact smallEvalValFrame env (toSmallSt s) e (toSmallSt s') v
              ((.ctannot () t), env) env (toSmallSt s') v ih' (by
                intro env'
                simp [smallEStep, smallContinue, smallReturn])
        | err err =>
            cases err with
            | raise v =>
                exact smallEvalRaiseFrame env (toSmallSt s) e (toSmallSt s') v
                  ((.ctannot () t), env) (toSmallSt s') v ih' (by
                    intro env'
                    simp [smallEStep])
            | abort a =>
                exact smallEvalAbortFrame env (toSmallSt s) e (toSmallSt s') a
                  ((.ctannot () t), env) ih'
      simpa [toSmallRes, toSmallSt] using
        (smallEvalTannot (α := σ) env (toSmallSt s) e t []
          (toSmallSt bv.1, bv.2)).mpr hframe
  case lannot =>
      intro ck env e l s bv heval ih hck
      subst ck
      have ih' := ih rfl
      have hframe : smallEval env (toSmallSt s) e [((.clannot () l), env)]
          (toSmallSt bv.1, bv.2) := by
        rcases bv with ⟨s', res⟩
        cases res with
        | val v =>
            exact smallEvalValFrame env (toSmallSt s) e (toSmallSt s') v
              ((.clannot () l), env) env (toSmallSt s') v ih' (by
                intro env'
                simp [smallEStep, smallContinue, smallReturn])
        | err err =>
            cases err with
            | raise v =>
                exact smallEvalRaiseFrame env (toSmallSt s) e (toSmallSt s') v
                  ((.clannot () l), env) (toSmallSt s') v ih' (by
                    intro env'
                    simp [smallEStep])
            | abort a =>
                exact smallEvalAbortFrame env (toSmallSt s) e (toSmallSt s') a
                  ((.clannot () l), env) ih'
      simpa [toSmallRes, toSmallSt] using
        (smallEvalLannot (α := σ) env (toSmallSt s) e l []
          (toSmallSt bv.1, bv.2)).mpr hframe
  case handleMatch =>
      intro ck env e pes v s1 s2 bv heval hmatch hcan ih_eval ih_match hck
      subst ck
      have ihE := ih_eval rfl
      have ihM := ih_match rfl
      let chandleFrame : SmallCtxt := ((.chandle () pes), env)
      let cmatCheckFrame : SmallCtxt := ((.cmatCheck () pes v), env)
      let cmatFrame : SmallCtxt := ((.cmat () pes v), env)
      have hstep1 : ∀ (env' : SemEnv Value),
          smallEStep (env', toSmallSt s2, .exn v, [chandleFrame]) =
            .estep (env', toSmallSt s2, .val v, [cmatCheckFrame]) := by
        intro env'
        simp [smallEStep, chandleFrame, cmatCheckFrame]
      rcases smallEvalRaiseTrans env (toSmallSt s1) e (toSmallSt s2) v
          chandleFrame (toSmallSt s2) (.val v) [cmatCheckFrame] ihE hstep1 with
        ⟨env', hrtc1⟩
      have hstep2 : smallEStepReln (env', toSmallSt s2, .val v,
          [cmatCheckFrame]) (env, toSmallSt s2, .val v, [cmatFrame]) := by
        simp [smallEStepReln, smallEStep, smallContinue, cmatCheckFrame,
          cmatFrame, toSmallSt, hcan]
      have hpre := Relation.ReflTransGen.tail hrtc1 hstep2
      have alt := smallEvalMatchThm env (toSmallSt s2) v pes v
        (toSmallRes bv) ihM env
      have hframe := smallEvalOfPrefixAlt env (toSmallSt s1) e
        [chandleFrame] env (toSmallSt s2) (.val v) [cmatFrame]
        (toSmallRes bv) hpre alt
      exact (smallEvalHandle (α := σ) (β := Unit) env (toSmallSt s1) () e pes
        [] (toSmallRes bv)).mpr hframe
  case handleNoMatch =>
      intro ck env e pes v s1 s2 heval hcan ih_eval hck
      subst ck
      have ihE := ih_eval rfl
      let chandleFrame : SmallCtxt := ((.chandle () pes), env)
      let cmatCheckFrame : SmallCtxt := ((.cmatCheck () pes v), env)
      have hstep1 : ∀ (env' : SemEnv Value),
          smallEStep (env', toSmallSt s2, .exn v, [chandleFrame]) =
            .estep (env', toSmallSt s2, .val v, [cmatCheckFrame]) := by
        intro env'
        simp [smallEStep, chandleFrame, cmatCheckFrame]
      rcases smallEvalRaiseTrans env (toSmallSt s1) e (toSmallSt s2) v
          chandleFrame (toSmallSt s2) (.val v) [cmatCheckFrame] ihE hstep1 with
        ⟨env', hrtc1⟩
      have hcanFalse : canPmatchAll env.c s2.refs (pes.map Prod.fst) v =
          false := by
        cases hb : canPmatchAll env.c s2.refs (pes.map Prod.fst) v
        all_goals simp_all
      have hstepAbort : smallEStep (env', toSmallSt s2, .val v,
          [cmatCheckFrame]) = .eabort .typeError := by
        simp [smallEStep, smallContinue, cmatCheckFrame, toSmallSt, hcanFalse]
      have hframe := smallEvalOfAbortRtc env (toSmallSt s1) e
        [chandleFrame] (toSmallSt s2) .typeError env' (.val v)
        [cmatCheckFrame] hrtc1 hstepAbort
      exact (smallEvalHandle (α := σ) (β := Unit) env (toSmallSt s1) () e pes
        [] (toSmallRes (s2, .err (.abort .typeError)))).mpr hframe
  case logVal =>
      intro ck env op e1 e2 v bv s1 s2 he1 hlog ih hck
      subst ck
      have ih' := ih rfl
      let clogFrame : SmallCtxt := ((.clog op () e2), env)
      have hframe := smallEvalValFrame env (toSmallSt s1) e1 (toSmallSt s2) v
        clogFrame env (toSmallSt s2) bv ih' (by
          intro env'
          simp [smallEStep, smallContinue, smallReturn, clogFrame, hlog])
      exact (smallEvalLog (α := σ) env (toSmallSt s1) op e1 e2 []
        (toSmallRes (s2, .val bv))).mpr hframe
  case logNone =>
      intro ck env op e1 e2 v s1 s2 he1 hlog ih hck
      subst ck
      have ih' := ih rfl
      let clogFrame : SmallCtxt := ((.clog op () e2), env)
      have hframe := smallEvalValAbortFrame env (toSmallSt s1) e1
        (toSmallSt s2) v clogFrame .typeError ih' (by
          intro env'
          simp [smallEStep, smallContinue, clogFrame, hlog])
      exact (smallEvalLog (α := σ) env (toSmallSt s1) op e1 e2 []
        (toSmallRes (s2, .err (.abort .typeError)))).mpr hframe
  case logErr =>
      intro ck env op e1 e2 err s s' he1 ih hck
      subst ck
      have ih' := ih rfl
      let clogFrame : SmallCtxt := ((.clog op () e2), env)
      have hframe := smallEvalErrAddCtxtOriginal (toSmallSt s) env e1 []
        err [clogFrame] (toSmallSt s') ?_ ih'
      · exact (smallEvalLog (α := σ) env (toSmallSt s) op e1 e2 []
          (toSmallRes (s', .err err))).mpr hframe
      · intro x hx hex
        simp only [List.mem_singleton] at hx
        rcases hex with ⟨pes, env', heq⟩
        rw [hx] at heq
        dsimp only [clogFrame] at heq
        cases heq
  case logExp =>
      intro ck env op e1 e2 v e' bv s1 s2 he1 hlog he2 ih_he1 ih_he2 hck
      subst ck
      have ihE := ih_he1 rfl
      have ih2 := ih_he2 rfl
      let clogFrame : SmallCtxt := ((.clog op () e2), env)
      have hframe := smallEvalValStep env (toSmallSt s1) e1 (toSmallSt s2) v
        clogFrame env (toSmallSt s2) (.exp e') [] (toSmallRes bv) ihE
        (by
          intro env'
          simp [smallEStep, smallContinue, clogFrame, hlog])
        (altSmallEvalOfSmallEval env (toSmallSt s2) e' [] (toSmallRes bv) ih2)
      exact (smallEvalLog (α := σ) env (toSmallSt s1) op e1 e2 []
        (toSmallRes bv)).mpr hframe
  case ifExp =>
      intro ck env e1 e2 e3 v e' bv s1 s2 he1 hif he2 ih_he1 ih_he2 hck
      subst ck
      have ihE := ih_he1 rfl
      have ih2 := ih_he2 rfl
      let cifFrame : SmallCtxt := ((.cif () e2 e3), env)
      have hframe := smallEvalValStep env (toSmallSt s1) e1 (toSmallSt s2) v
        cifFrame env (toSmallSt s2) (.exp e') [] (toSmallRes bv) ihE
        (by
          intro env'
          simp [smallEStep, smallContinue, cifFrame, hif])
        (altSmallEvalOfSmallEval env (toSmallSt s2) e' [] (toSmallRes bv) ih2)
      exact (smallEvalIf (α := σ) env (toSmallSt s1) e1 e2 e3 []
        (toSmallRes bv)).mpr hframe
  case ifNone =>
      intro ck env e1 e2 e3 v s1 s2 he1 hif ih hck
      subst ck
      have ih' := ih rfl
      let cifFrame : SmallCtxt := ((.cif () e2 e3), env)
      have hframe := smallEvalValAbortFrame env (toSmallSt s1) e1
        (toSmallSt s2) v cifFrame .typeError ih' (by
          intro env'
          simp [smallEStep, smallContinue, cifFrame, hif])
      exact (smallEvalIf (α := σ) env (toSmallSt s1) e1 e2 e3 []
        (toSmallRes (s2, .err (.abort .typeError)))).mpr hframe
  case ifErr =>
      intro ck env e1 e2 e3 err s s' he1 ih hck
      subst ck
      have ih' := ih rfl
      let cifFrame : SmallCtxt := ((.cif () e2 e3), env)
      have hframe := smallEvalErrAddCtxtOriginal (toSmallSt s) env e1 []
        err [cifFrame] (toSmallSt s') ?_ ih'
      · exact (smallEvalIf (α := σ) env (toSmallSt s) e1 e2 e3 []
          (toSmallRes (s', .err err))).mpr hframe
      · intro x hx hex
        simp only [List.mem_singleton] at hx
        rcases hex with ⟨pes, env', heq⟩
        rw [hx] at heq
        dsimp only [cifFrame] at heq
        cases heq
  case matMatch =>
      intro ck env e pes v bv s1 s2 heval hmatch hcan ih_eval ih_match hck
      subst ck
      have ihE := ih_eval rfl
      have ihM := ih_match rfl
      let cmatCheckFrame : SmallCtxt := ((.cmatCheck () pes bindExnV), env)
      let cmatFrame : SmallCtxt := ((.cmat () pes bindExnV), env)
      have hframe := smallEvalValStep env (toSmallSt s1) e (toSmallSt s2) v
        cmatCheckFrame env (toSmallSt s2) (.val v) [cmatFrame] (toSmallRes bv)
        ihE
        (by
          intro env'
          simp [smallEStep, smallContinue, cmatCheckFrame, cmatFrame,
            toSmallSt, hcan])
        (smallEvalMatchThm env (toSmallSt s2) v pes bindExnV (toSmallRes bv)
          ihM env)
      exact (smallEvalMatch (α := σ) (β := Unit) env (toSmallSt s1) e pes
        [] (toSmallRes bv) ()).mpr hframe
  case matErr =>
      intro ck env e pes err s s' heval ih hck
      subst ck
      have ih' := ih rfl
      let cmatCheckFrame : SmallCtxt := ((.cmatCheck () pes bindExnV), env)
      have hframe := smallEvalErrAddCtxtOriginal (toSmallSt s) env e []
        err [cmatCheckFrame] (toSmallSt s') ?_ ih'
      · exact (smallEvalMatch (α := σ) (β := Unit) env (toSmallSt s) e pes
          [] (toSmallRes (s', .err err)) ()).mpr hframe
      · intro x hx hex
        simp only [List.mem_singleton] at hx
        rcases hex with ⟨pes, env', heq⟩
        rw [hx] at heq
        dsimp only [cmatCheckFrame] at heq
        cases heq
  case matNoMatch =>
      intro ck env e pes v s1 s2 heval hcan ih hck
      subst ck
      have ih' := ih rfl
      let cmatCheckFrame : SmallCtxt := ((.cmatCheck () pes bindExnV), env)
      have hcanFalse : canPmatchAll env.c s2.refs (pes.map Prod.fst) v =
          false := by
        cases hb : canPmatchAll env.c s2.refs (pes.map Prod.fst) v
        all_goals simp_all
      have hframe := smallEvalValAbortFrame env (toSmallSt s1) e
        (toSmallSt s2) v cmatCheckFrame .typeError ih' (by
          intro env'
          simp [smallEStep, smallContinue, cmatCheckFrame, toSmallSt,
            hcanFalse])
      exact (smallEvalMatch (α := σ) (β := Unit) env (toSmallSt s1) e pes
        [] (toSmallRes (s2, .err (.abort .typeError))) ()).mpr hframe
  case letExp =>
      intro ck env n e1 e2 v bv s1 s2 he1 he2 ih_he1 ih_he2 hck
      subst ck
      have ihE := ih_he1 rfl
      have ih2 := ih_he2 rfl
      let cletFrame : SmallCtxt := ((.clet n () e2), env)
      have hframe := smallEvalValStep env (toSmallSt s1) e1 (toSmallSt s2) v
        cletFrame { env with v := nsOptBind n v env.v } (toSmallSt s2)
        (.exp e2) [] (toSmallRes bv) ihE
        (by
          intro env'
          simp [smallEStep, smallContinue, cletFrame])
        (altSmallEvalOfSmallEval { env with v := nsOptBind n v env.v }
          (toSmallSt s2) e2 [] (toSmallRes bv) ih2)
      exact (smallEvalLet (α := σ) env (toSmallSt s1) n e1 e2 []
        (toSmallRes bv)).mpr hframe
  case letErr =>
      intro ck env n e1 e2 err s s' he1 ih hck
      subst ck
      have ih' := ih rfl
      let cletFrame : SmallCtxt := ((.clet n () e2), env)
      have hframe := smallEvalErrAddCtxtOriginal (toSmallSt s) env e1 []
        err [cletFrame] (toSmallSt s') ?_ ih'
      · exact (smallEvalLet (α := σ) env (toSmallSt s) n e1 e2 []
          (toSmallRes (s', .err err))).mpr hframe
      · intro x hx hex
        simp only [List.mem_singleton] at hx
        rcases hex with ⟨pes, env', heq⟩
        rw [hx] at heq
        dsimp only [cletFrame] at heq
        cases heq
  case conNone =>
      intro ck env cn es vs s s' v hcheck hconv hlist ih_list hck
      subst ck
      have ihL := ih_list rfl
      rcases listEndCase es with hnil | ⟨e, es', hes⟩
      · subst hnil
        cases hlist
        simp only [List.length_nil] at hcheck
        simp only [List.reverse_nil] at hconv
        have hstep : smallEStepReln (env, toSmallSt s, .exp (.con cn []), [])
            (env, toSmallSt s, .val v, []) := by
          simp [smallEStepReln, smallEStep, smallReturn, hcheck, hconv]
        exact smallEvalOfValRtc env (toSmallSt s) (.con cn []) []
          (toSmallSt s) v env (Relation.ReflTransGen.single hstep)
      · subst hes
        simp only [List.reverse_append, List.reverse_singleton,
          List.singleton_append] at ihL
        cases ihL with
        | @consVal s1c envc ec esc v0 vs_tail s2c s3c env'c hstep htail =>
            have hlen := smallEvalListLength env s2c es'.reverse
              (toSmallSt s', .val vs_tail) htail vs_tail (toSmallSt s') rfl
            have hlen' : es'.length = vs_tail.length := by simpa using hlen
            have hcheck' : doConCheck env.c cn (0 + 1 + vs_tail.length) = true := by
              have heq' : 0 + 1 + vs_tail.length = es'.length + 1 := by omega
              have hck' := hcheck
              simp only [List.length_append, List.length_singleton] at hck'
              rw [heq']
              exact hck'
            have hconv' : buildConv env.c cn
                ((([] : List Value).reverse ++ [v0] ++ vs_tail).reverse) =
                  some v := by
              simpa [List.reverse_cons, List.append_assoc] using hconv
            have hrtc := smallEvalListStep (α := σ) env s2c es'.reverse
              (toSmallSt s', .val vs_tail) htail e v0 vs_tail cn [] env'c
              (toSmallSt s) (toSmallSt s') v ⟨hcheck', hconv', rfl, hstep⟩
            have he := smallEvalOfValRtc env (toSmallSt s) e
              [(.ccon cn [] () es'.reverse, env)] (toSmallSt s') v env hrtc
            exact (smallEvalCon (α := σ) (β := Unit) env (toSmallSt s) cn e
              es' () [] (toSmallSt s', .val v) hcheck).mpr he
  case conErr =>
      intro ck env cn es err s s' hcheck hlist ih_list hck
      subst ck
      cases err with
      | raise err_v =>
          have ihL := ih_list rfl
          rcases listEndCase es with hnil | ⟨e, es', hes⟩
          · subst hnil
            cases hlist
          · subst hes
            simp only [List.reverse_append, List.reverse_singleton,
              List.singleton_append] at ihL
            cases ihL with
            | @consRaiseExn s1c envc ec esc env'c s3c err_vc hstep =>
                let frame : SmallCtxt :=
                  ((.ccon cn [] () es'.reverse), env)
                have hlift := eStepAddCtxt (toSmallSt s) env (.exp e) []
                  (toSmallSt s') env'c (.exn err_v) [] [frame] hstep
                have hdrop : smallEStepReln (env'c, toSmallSt s', .exn err_v,
                    [frame]) (env'c, toSmallSt s', .exn err_v, []) := by
                  simp [smallEStepReln, smallEStep, frame]
                have hrtc := Relation.ReflTransGen.tail hlift hdrop
                have he := smallEvalOfRaiseRtc env (toSmallSt s) e [frame]
                  (toSmallSt s') err_v env'c hrtc
                exact (smallEvalCon (α := σ) (β := Unit) env (toSmallSt s)
                  cn e es' () [] (toSmallSt s', .err (.raise err_v))
                  hcheck).mpr he
            | @consRaiseTail s1c envc ec esc env'c s2c s3c vc err_vc
                hstep htail =>
                let frame : SmallCtxt :=
                  ((.ccon cn [] () es'.reverse), env)
                have hlen : es'.reverse.length = es'.length := by simp
                have hcond : doConCheck env.c cn
                    (0 + 1 + es'.reverse.length) = true := by
                  have heq : 0 + 1 + es'.reverse.length =
                      (es' ++ [e]).length := by
                    rw [hlen]
                    simp
                    omega
                  rw [heq]
                  exact hcheck
                have hErr := smallEvalListErr (α := σ) env s2c es'.reverse
                  (toSmallSt s', .err (.raise err_v)) htail (.exp e) vc
                  err_v cn [] env'c (toSmallSt s) (toSmallSt s')
                  ⟨hcond, rfl, hstep⟩
                rcases hErr with ⟨env'', hrtc⟩
                have he := smallEvalOfRaiseRtc env (toSmallSt s) e [frame]
                  (toSmallSt s') err_v env'' hrtc
                exact (smallEvalCon (α := σ) (β := Unit) env (toSmallSt s)
                  cn e es' () [] (toSmallSt s', .err (.raise err_v))
                  hcheck).mpr he
      | abort a =>
          have ihL := ih_list rfl
          rcases listEndCase es with hnil | ⟨e, es', hes⟩
          · subst hnil
            cases hlist
          · subst hes
            simp only [List.reverse_append, List.reverse_singleton,
              List.singleton_append] at ihL
            cases ihL with
            | @consAbortStep ac s1c envc ec esc e' c' env'c s3c
                hstep habort =>
                let frame : SmallCtxt :=
                  ((.ccon cn [] () es'.reverse), env)
                have hlift := eStepAddCtxt (toSmallSt s) env (.exp e) []
                  (toSmallSt s') env'c e' c' [frame] hstep
                have hstep' := eSingleErrorAddCtxtOptimise env'c
                  (toSmallSt s') e' c' [frame] a habort
                have he := smallEvalOfAbortRtc env (toSmallSt s) e [frame]
                  (toSmallSt s') a env'c e' (c' ++ [frame]) hlift hstep'
                exact (smallEvalCon (α := σ) (β := Unit) env (toSmallSt s)
                  cn e es' () [] (toSmallSt s', .err (.abort a)) hcheck).mpr he
            | @consAbortTail ac s1c envc ec esc env'c s2c vc s3c
                hstep htail =>
                let frame : SmallCtxt :=
                  ((.ccon cn [] () es'.reverse), env)
                have hlen : es'.reverse.length = es'.length := by simp
                have hcond : doConCheck env.c cn
                    (0 + 1 + es'.reverse.length) = true := by
                  have heq : 0 + 1 + es'.reverse.length =
                      (es' ++ [e]).length := by
                    rw [hlen]
                    simp
                    omega
                  rw [heq]
                  exact hcheck
                have hErr := smallEvalListTerr (α := σ) (β := Unit)
                  env s2c es'.reverse (toSmallSt s', .err (.abort a))
                  htail (.exp e) vc () cn [] env'c (toSmallSt s)
                  (toSmallSt s') a ⟨hcond, rfl, hstep⟩
                rcases hErr with ⟨env'', e'', c'', hrtc, habort''⟩
                have he := smallEvalOfAbortRtc env (toSmallSt s) e [frame]
                  (toSmallSt s') a env'' e'' c'' hrtc habort''
                exact (smallEvalCon (α := σ) (β := Unit) env (toSmallSt s)
                  cn e es' () [] (toSmallSt s', .err (.abort a))
                  hcheck).mpr he
  case nil =>
      intro ck env s hck
      subst ck
      simpa [toSmallRes, toSmallSt] using SmallEvalList.nil env (toSmallSt s)
  case appFunApp =>
      intro op ck env es vs env' e bv s1 s2 hlist happ hclock hclass
        heval ihList ihEval hck
      subst ck
      have hlistSmall := ihList rfl
      have hih : smallEval env' (toSmallSt s2) e [] (toSmallRes bv) := by
        simpa using ihEval rfl
      have hnext := altSmallEvalOfSmallEval env' (toSmallSt s2) e []
        (toSmallRes bv) hih
      have hget : getOpClass op = .funApp :=
        ((getOpClassOpClass op).1).mpr hclass
      have happApp : smallApplication op env (toSmallSt s2) vs.reverse [] =
          .estep (env', toSmallSt s2, .exp e, []) := by
        simp [smallApplication, hget, happ]
      exact smallEvalAppOfEstep env (toSmallSt s1) op es (toSmallSt s2) vs
        hlistSmall env' (toSmallSt s2) (.exp e) [] (toSmallRes bv)
        happApp hnext
  case appFunAppTimeout =>
      intro op ck env es vs env' e s1 s2 hlist happ hclock hclass
        hckTrue ihList hckFalse
      rw [hckFalse] at hckTrue
      cases hckTrue
  case appFunAppNone =>
      intro op ck env es vs s1 s2 hlist happ hclass ihList hck
      subst ck
      have hlistSmall := ihList rfl
      have hget : getOpClass op = .funApp :=
        ((getOpClassOpClass op).1).mpr hclass
      have happApp : smallApplication op env (toSmallSt s2) vs.reverse [] =
          .eabort .typeError := by
        simp [smallApplication, hget, happ]
      exact smallEvalAppOfAbort env (toSmallSt s1) op es (toSmallSt s2) vs
        hlistSmall .typeError happApp
  case appSimple =>
      intro ck env op es vs res s1 s2 refs' ffi' hlist happ hclass
        ihList hck
      subst ck
      have hlistSmall := ihList rfl
      have hget : getOpClass op = .simple :=
        ((getOpClassOpClass op).2.1).mpr hclass
      cases res with
      | val v =>
          have happApp : smallApplication op env (toSmallSt s2) vs.reverse [] =
              .estep (env, (refs', ffi'), .val v, []) := by
            simp [smallApplication, hget, toSmallSt, happ, smallReturn]
          have hnext := altSmallEval_val_nil env (refs', ffi') v
          have hsmall := smallEvalAppOfEstep env (toSmallSt s1) op es
            (toSmallSt s2) vs hlistSmall env (refs', ffi') (.val v) []
            ((refs', ffi'), .val v) happApp hnext
          simpa [toSmallRes, toSmallSt] using hsmall
      | err err =>
          cases err with
          | raise v =>
              have happApp :
                  smallApplication op env (toSmallSt s2) vs.reverse [] =
                    .estep (env, (refs', ffi'), .exn v, []) := by
                simp [smallApplication, hget, toSmallSt, happ]
              have hnext := altSmallEval_exn_nil env (refs', ffi') v
              have hsmall := smallEvalAppOfEstep env (toSmallSt s1) op es
                (toSmallSt s2) vs hlistSmall env (refs', ffi') (.exn v) []
                ((refs', ffi'), .err (.raise v)) happApp hnext
              simpa [toSmallRes, toSmallSt] using hsmall
          | abort a =>
              have hstate : (refs', ffi') = (s2.refs, s2.ffi) :=
                doApp_type_error (s2.refs, s2.ffi) op vs.reverse
                  (refs', ffi') a happ
              have hfst : refs' = s2.refs := congrArg Prod.fst hstate
              have hsnd : ffi' = s2.ffi := congrArg Prod.snd hstate
              have happApp :
                  smallApplication op env (toSmallSt s2) vs.reverse [] =
                    .eabort a := by
                simp [smallApplication, hget, toSmallSt, happ]
              have hsmall := smallEvalAppOfAbort env (toSmallSt s1) op es
                (toSmallSt s2) vs hlistSmall a happApp
              simpa [toSmallRes, toSmallSt, hfst, hsnd] using hsmall
  case appForceBadRef =>
      intro ck env op es vs s1 s2 hlist hclass hthunk ihList hck
      subst ck
      have hlistSmall := ihList rfl
      have hget : getOpClass op = .force :=
        ((getOpClassOpClass op).2.2).mpr hclass
      have happApp := smallApplication_force_badRef op env (toSmallSt s2)
        vs.reverse hget hthunk
      exact smallEvalAppOfAbort env (toSmallSt s1) op es (toSmallSt s2) vs
        hlistSmall .typeError happApp
  case appForceNotThunk =>
      intro ck env op es vs s1 s2 hlist hclass hthunk ihList hck
      subst ck
      have hlistSmall := ihList rfl
      have hget : getOpClass op = .force :=
        ((getOpClassOpClass op).2.2).mpr hclass
      have happApp := smallApplication_force_notThunk op env (toSmallSt s2)
        vs.reverse hget hthunk
      exact smallEvalAppOfAbort env (toSmallSt s1) op es (toSmallSt s2) vs
        hlistSmall .typeError happApp
  case appForceNoApp =>
      intro ck env op es vs s1 s2 f hlist hclass hthunk happ ihList hck
      subst ck
      have hlistSmall := ihList rfl
      have hget : getOpClass op = .force :=
        ((getOpClassOpClass op).2.2).mpr hclass
      rcases smallApplication_force_notEvaluated op env (toSmallSt s2)
          vs.reverse f hget hthunk with ⟨n, hshape, happApp⟩
      let cappFrame : SmallCtxt := ((.capp .opapp [.conv none []] () [], env))
      let cforceFrame : SmallCtxt := ((.cforce n, env))
      rcases smallEvalListAppValRTC env (toSmallSt s1) op es
          (toSmallSt s2) vs hlistSmall with ⟨envA, evA, cA, hpre, hstep⟩
      have hrtcVal : Relation.ReflTransGen smallEStepReln
          (env, toSmallSt s1, .exp (.app op es), [])
          (env, toSmallSt s2, .val f, [cappFrame, cforceFrame]) := by
        have hstep' : smallEStep (envA, toSmallSt s2, evA, cA) =
            .estep (env, toSmallSt s2, .val f, [cappFrame, cforceFrame]) := by
          rw [hstep, happApp]
        exact Relation.ReflTransGen.tail hpre hstep'
      have hstepAbort : smallEStep (env, toSmallSt s2, .val f,
          [cappFrame, cforceFrame]) = .eabort .typeError := by
        simp [smallEStep, smallContinue, smallApplication, getOpClass,
          cappFrame, happ]
      exact smallEvalOfAbortRtc env (toSmallSt s1) (.app op es) []
        (toSmallSt s2) .typeError env (.val f) [cappFrame, cforceFrame]
        hrtcVal hstepAbort
  case appForceEvaluated =>
      intro ck env op es vs v s1 s2 hlist hclass hthunk ihList hck
      subst ck
      have hlistSmall := ihList rfl
      have hget : getOpClass op = .force :=
        ((getOpClassOpClass op).2.2).mpr hclass
      have happApp := smallApplication_force_evaluated op env (toSmallSt s2)
        vs.reverse v hget hthunk
      have hnext := altSmallEval_val_nil env (toSmallSt s2) v
      exact smallEvalAppOfEstep env (toSmallSt s1) op es (toSmallSt s2) vs
        hlistSmall env (toSmallSt s2) (.val v) [] (toSmallSt s2, .val v)
        happApp hnext
  case appForceTimeout =>
      intro ck env op es vs s1 s2 f env_e hlist hclass hthunk happ
        hckTrue hclock ihList hckFalse
      rw [hckFalse] at hckTrue
      cases hckTrue
  case appForceErr =>
      intro ck env op es vs s1 s2 f env' e s3 err hlist hclass hthunk
        happ hclock heval ihList ihEval hck
      subst ck
      have hlistSmall := ihList rfl
      have hget : getOpClass op = .force :=
        ((getOpClassOpClass op).2.2).mpr hclass
      rcases smallApplication_force_notEvaluated op env (toSmallSt s2)
          vs.reverse f hget hthunk with ⟨n, hshape, happApp⟩
      have hih : smallEval env' (toSmallSt s2) e []
          (toSmallRes (s3, .err err)) := by
        simpa using ihEval rfl
      let cappFrame : SmallCtxt := ((.capp .opapp [.conv none []] () [], env))
      let cforceFrame : SmallCtxt := ((.cforce n, env))
      rcases smallEvalListAppValRTC env (toSmallSt s1) op es
          (toSmallSt s2) vs hlistSmall with ⟨envA, evA, cA, hpre, hstep⟩
      have hrtcVal : Relation.ReflTransGen smallEStepReln
          (env, toSmallSt s1, .exp (.app op es), [])
          (env, toSmallSt s2, .val f, [cappFrame, cforceFrame]) := by
        have hstep' : smallEStep (envA, toSmallSt s2, evA, cA) =
            .estep (env, toSmallSt s2, .val f, [cappFrame, cforceFrame]) := by
          rw [hstep, happApp]
        exact Relation.ReflTransGen.tail hpre hstep'
      have hstepCont : smallEStepReln
          (env, toSmallSt s2, .val f, [cappFrame, cforceFrame])
          (env', toSmallSt s2, .exp e, [cforceFrame]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallApplication,
          getOpClass, cappFrame, cforceFrame, happ]
      have hprefix : Relation.ReflTransGen smallEStepReln
          (env, toSmallSt s1, .exp (.app op es), [])
          (env', toSmallSt s2, .exp e, [cforceFrame]) :=
        Relation.ReflTransGen.trans hrtcVal
          (Relation.ReflTransGen.single hstepCont)
      have hframeSmall : smallEval env' (toSmallSt s2) e [cforceFrame]
          (toSmallRes (s3, .err err)) := by
        have hnot : ∀ x ∈ [cforceFrame],
            ¬ ∃ (pes : List (Pat × AstHOL.Exp))
              (env'' : SemEnv Value), x = (.chandle () pes, env'') := by
          intro x hx hex
          simp only [List.mem_singleton] at hx
          subst hx
          rcases hex with ⟨pes, env'', heq⟩
          simp [cforceFrame] at heq
        have hl := smallEvalErrAddCtxtOriginal (toSmallSt s2) env' e []
          err [cforceFrame] (toSmallSt s3) hnot hih
        simpa [toSmallRes] using hl
      exact smallEvalPrefix (α := σ) (β := Unit) (toSmallSt s1) env
        (.app op es) [] () (toSmallSt s2) env' e [cforceFrame]
        (toSmallRes (s3, .err err)) ⟨hprefix, hframeSmall⟩
  case appForceUpdateNone =>
      intro ck env op es vs s1 s2 f env' e s3 vs2 hlist hclass hthunk
        happ hclock heval hupdate ihList ihEval hck
      subst ck
      have hlistSmall := ihList rfl
      have hget : getOpClass op = .force :=
        ((getOpClassOpClass op).2.2).mpr hclass
      rcases smallApplication_force_notEvaluated op env (toSmallSt s2)
          vs.reverse f hget hthunk with ⟨n, hshape, happApp⟩
      have hih : smallEval env' (toSmallSt s2) e []
          (toSmallSt s3, .val vs2) := by
        simpa [toSmallRes] using ihEval rfl
      let cappFrame : SmallCtxt := ((.capp .opapp [.conv none []] () [], env))
      let cforceFrame : SmallCtxt := ((.cforce n, env))
      rcases smallEvalListAppValRTC env (toSmallSt s1) op es
          (toSmallSt s2) vs hlistSmall with ⟨envA, evA, cA, hpre, hstep⟩
      have hrtcVal : Relation.ReflTransGen smallEStepReln
          (env, toSmallSt s1, .exp (.app op es), [])
          (env, toSmallSt s2, .val f, [cappFrame, cforceFrame]) := by
        have hstep' : smallEStep (envA, toSmallSt s2, evA, cA) =
            .estep (env, toSmallSt s2, .val f, [cappFrame, cforceFrame]) := by
          rw [hstep, happApp]
        exact Relation.ReflTransGen.tail hpre hstep'
      have hstepCont : smallEStepReln
          (env, toSmallSt s2, .val f, [cappFrame, cforceFrame])
          (env', toSmallSt s2, .exp e, [cforceFrame]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallApplication,
          getOpClass, cappFrame, cforceFrame, happ]
      have hprefix : Relation.ReflTransGen smallEStepReln
          (env, toSmallSt s1, .exp (.app op es), [])
          (env', toSmallSt s2, .exp e, [cforceFrame]) :=
        Relation.ReflTransGen.trans hrtcVal
          (Relation.ReflTransGen.single hstepCont)
      rcases hih with ⟨envE, hrtcE⟩
      have hrtcELift := eStepAddCtxt (toSmallSt s2) env' (.exp e) []
        (toSmallSt s3) envE (.val vs2) [] [cforceFrame] hrtcE
      have hupdate' : updateThunk [.loc false n] s3.refs [vs2] = none := by
        simpa [hshape] using hupdate
      have hcontAbort := smallEStep_val_cforce_abort env (toSmallSt s3)
        vs2 n hupdate'
      have hsmallE : smallEval env' (toSmallSt s2) e [cforceFrame]
          (toSmallSt s3, .err (.abort .typeError)) :=
        smallEvalOfAbortRtc env' (toSmallSt s2) e [cforceFrame]
          (toSmallSt s3) .typeError envE (.val vs2) [cforceFrame]
          hrtcELift hcontAbort
      exact smallEvalPrefix (α := σ) (β := Unit) (toSmallSt s1) env
        (.app op es) [] () (toSmallSt s2) env' e [cforceFrame]
        (toSmallSt s3, .err (.abort .typeError)) ⟨hprefix, hsmallE⟩
  case appForceUpdateSome =>
      intro ck env op es vs s1 s2 f env' e s3 vs2 refs hlist hclass
        hthunk happ hclock heval hupdate ihList ihEval hck
      subst ck
      have hlistSmall := ihList rfl
      have hget : getOpClass op = .force :=
        ((getOpClassOpClass op).2.2).mpr hclass
      rcases smallApplication_force_notEvaluated op env (toSmallSt s2)
          vs.reverse f hget hthunk with ⟨n, hshape, happApp⟩
      have hih : smallEval env' (toSmallSt s2) e []
          (toSmallSt s3, .val vs2) := by
        simpa [toSmallRes] using ihEval rfl
      let cappFrame : SmallCtxt := ((.capp .opapp [.conv none []] () [], env))
      let cforceFrame : SmallCtxt := ((.cforce n, env))
      rcases smallEvalListAppValRTC env (toSmallSt s1) op es
          (toSmallSt s2) vs hlistSmall with ⟨envA, evA, cA, hpre, hstep⟩
      have hrtcVal : Relation.ReflTransGen smallEStepReln
          (env, toSmallSt s1, .exp (.app op es), [])
          (env, toSmallSt s2, .val f, [cappFrame, cforceFrame]) := by
        have hstep' : smallEStep (envA, toSmallSt s2, evA, cA) =
            .estep (env, toSmallSt s2, .val f, [cappFrame, cforceFrame]) := by
          rw [hstep, happApp]
        exact Relation.ReflTransGen.tail hpre hstep'
      have hstepCont : smallEStepReln
          (env, toSmallSt s2, .val f, [cappFrame, cforceFrame])
          (env', toSmallSt s2, .exp e, [cforceFrame]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallApplication,
          getOpClass, cappFrame, cforceFrame, happ]
      have hprefix : Relation.ReflTransGen smallEStepReln
          (env, toSmallSt s1, .exp (.app op es), [])
          (env', toSmallSt s2, .exp e, [cforceFrame]) :=
        Relation.ReflTransGen.trans hrtcVal
          (Relation.ReflTransGen.single hstepCont)
      rcases hih with ⟨envE, hrtcE⟩
      have hrtcELift := eStepAddCtxt (toSmallSt s2) env' (.exp e) []
        (toSmallSt s3) envE (.val vs2) [] [cforceFrame] hrtcE
      have hupdate' : updateThunk [.loc false n] s3.refs [vs2] = some refs := by
        simpa [hshape] using hupdate
      have hcontSome := smallEStep_val_cforce_some env (toSmallSt s3)
        vs2 n refs hupdate'
      have hrtcFinal := Relation.ReflTransGen.tail hrtcELift hcontSome
      have hrtcFull := Relation.ReflTransGen.trans hprefix hrtcFinal
      have hval : smallEval env (toSmallSt s1) (.app op es) []
          ((refs, s3.ffi), .val vs2) :=
        smallEvalOfValRtc env (toSmallSt s1) (.app op es) [] (refs, s3.ffi)
          vs2 env hrtcFull
      simpa [toSmallRes, toSmallSt] using hval
  case appBad =>
      intro ck env op es vs s1 s2 hlist happ hclass1 hclass2 ihList hck
      subst ck
      have hlistSmall := ihList rfl
      have hgetNotFun : getOpClass op ≠ .funApp := by
        intro hg
        exact hclass1 (((getOpClassOpClass op).1).mp hg)
      have hgetNotForce : getOpClass op ≠ .force := by
        intro hg
        exact hclass2 (((getOpClassOpClass op).2.2).mp hg)
      have happApp : smallApplication op env (toSmallSt s2) vs.reverse [] =
          .eabort .typeError := by
        cases hg : getOpClass op with
        | funApp => exact absurd hg hgetNotFun
        | force => exact absurd hg hgetNotForce
        | simple => simp [smallApplication, hg, toSmallSt, happ]
        | evalOp => simp [smallApplication, hg, toSmallSt, happ]
      exact smallEvalAppOfAbort env (toSmallSt s1) op es (toSmallSt s2) vs
        hlistSmall .typeError happApp
  case appErr =>
      intro ck env op es err s1 s2 hlist ihList hck
      subst ck
      exact smallEvalAppOfListErr env (toSmallSt s1) op es (toSmallSt s2)
        err (ihList rfl)
  case consVal =>
      intro ck env e es v vs s1 s2 s3 he hlist ihE ihL hck
      subst ck
      have hE := ihE rfl
      simp only [smallEval] at hE
      rcases hE with ⟨env', hrtc⟩
      exact SmallEvalList.consVal hrtc (ihL rfl)
  case consErr =>
      intro ck env e es err s s' he ih hck
      subst ck
      cases err with
      | raise v =>
          have hE := ih rfl
          simp only [smallEval] at hE
          rcases hE with ⟨env', hrtc⟩
          exact SmallEvalList.consRaiseExn hrtc
      | abort a =>
          have hE := ih rfl
          simp only [smallEval] at hE
          rcases hE with ⟨env', e', c', hrtc, hstep⟩
          exact SmallEvalList.consAbortStep hrtc hstep
  case consTailErr =>
      intro ck env e es v err s1 s2 s3 he hlist ihE ihL hck
      subst ck
      cases err with
      | raise err_v =>
          have hE := ihE rfl
          simp only [smallEval] at hE
          rcases hE with ⟨env', hrtc⟩
          exact SmallEvalList.consRaiseTail hrtc (ihL rfl)
      | abort a =>
          have hE := ihE rfl
          simp only [smallEval] at hE
          rcases hE with ⟨env', hrtc⟩
          exact SmallEvalList.consAbortTail hrtc (ihL rfl)
  case nil =>
      intro ck env v err_v s hck
      subst ck
      simpa [toSmallRes, toSmallSt] using
        SmallEvalMatch.nil env (toSmallSt s) err_v v
  case consMatch =>
      intro ck env env' v p pes e bv err_v s hdistinct hmatch heval ih hck
      subst ck
      exact SmallEvalMatch.match hdistinct (by simpa [toSmallSt] using hmatch)
        (ih rfl)
  case consNoMatch =>
      intro ck env v p e pes bv s err_v hdistinct hmatch hrest ih hck
      subst ck
      exact SmallEvalMatch.noMatch hdistinct (by simpa [toSmallSt] using hmatch)
        (ih rfl)
  case consTypeError =>
      intro ck env v p e pes s err_v hmatch hck
      subst ck
      exact SmallEvalMatch.typeError (by simpa [toSmallSt] using hmatch)
  case consBadBindings =>
      intro ck env v p e pes s err_v hnot hck
      subst ck
      exact SmallEvalMatch.badDistinct hnot

private theorem bigExpToSmallExpList {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (es : List AstHOL.Exp)
      (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r → ck = false →
        SmallEvalList env (toSmallSt s) es (toSmallRes r) := by
  intro ck env s es r h
  apply BigStepEvaluateList.rec
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun ck env s es r _ => ck = false →
      SmallEvalList env (toSmallSt s) es (toSmallRes r))
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
  case t => exact h
  case nil =>
      intro ck env s hck
      subst ck
      simpa [toSmallRes, toSmallSt] using SmallEvalList.nil env (toSmallSt s)
  case consVal =>
      intro ck env e es v vs s1 s2 s3 he hlist ihE ihL hck
      have hE := bigExpToSmallExpExpr ck env s1 e (s2, .val v) he hck
      simp only [smallEval] at hE
      rcases hE with ⟨env', hrtc⟩
      exact SmallEvalList.consVal hrtc (ihL hck)
  case consErr =>
      intro ck env e es err s s' he ih hck
      have hE := bigExpToSmallExpExpr ck env s e (s', .err err) he hck
      cases err with
      | raise v =>
          simp only [smallEval] at hE
          rcases hE with ⟨env', hrtc⟩
          exact SmallEvalList.consRaiseExn hrtc
      | abort a =>
          simp only [smallEval] at hE
          rcases hE with ⟨env', e', c', hrtc, hstep⟩
          exact SmallEvalList.consAbortStep hrtc hstep
  case consTailErr =>
      intro ck env e es v err s1 s2 s3 he hlist ihE ihL hck
      have hE := bigExpToSmallExpExpr ck env s1 e (s2, .val v) he hck
      cases err with
      | raise err_v =>
          simp only [smallEval] at hE
          rcases hE with ⟨env', hrtc⟩
          exact SmallEvalList.consRaiseTail hrtc (ihL hck)
      | abort a =>
          simp only [smallEval] at hE
          rcases hE with ⟨env', hrtc⟩
          exact SmallEvalList.consAbortTail hrtc (ihL hck)
  all_goals
    intros
    trivial

private theorem bigExpToSmallExpMatch {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r → ck = false →
        SmallEvalMatch env (toSmallSt s) v pes err_v (toSmallRes r) := by
  intro ck env s v pes err_v r h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun ck env s v pes err_v r _ => ck = false →
      SmallEvalMatch env (toSmallSt s) v pes err_v (toSmallRes r))
  case t => exact h
  case nil =>
      intros
      trivial
  case nil =>
      intro ck env v err_v s hck
      subst ck
      simpa [toSmallRes, toSmallSt] using
        SmallEvalMatch.nil env (toSmallSt s) err_v v
  case consMatch =>
      intro ck env env' v p pes e bv err_v s hdistinct hmatch heval ih hck
      have hsmall := bigExpToSmallExpExpr ck
        { env with v := nsAppend (alistToNs env') env.v } s e bv heval hck
      exact SmallEvalMatch.match hdistinct (by simpa [toSmallSt] using hmatch)
        hsmall
  case consNoMatch =>
      intro ck env v p e pes bv s err_v hdistinct hmatch hrest ih hck
      exact SmallEvalMatch.noMatch hdistinct (by simpa [toSmallSt] using hmatch)
        (ih hck)
  case consTypeError =>
      intro ck env v p e pes s err_v hmatch hck
      exact SmallEvalMatch.typeError (by simpa [toSmallSt] using hmatch)
  case consBadBindings =>
      intro ck env v p e pes s err_v hnot hck
      exact SmallEvalMatch.badDistinct hnot
  all_goals
    intros
    trivial

/-- HOL `big_exp_to_small_exp` (`bigSmallEquivScript.sml:55-800`).
    Proof-length note: HOL's proof is 734 lines; this port is 1260 lines with
    the private helpers counted (7 own lines and 1253 helper lines, about 1.7x),
    because the mutual induction and every constructor, application, list and
    thunk case are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "big_exp_to_small_exp" 55]
theorem bigExpToSmallExp {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r : State σ × Result Value Value),
      BigStepEvaluate ck env s e r → ck = false →
        smallEval env (toSmallSt s) e [] (toSmallRes r)) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
        (es : List AstHOL.Exp) (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r → ck = false →
        SmallEvalList env (toSmallSt s) es (toSmallRes r)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r → ck = false →
        SmallEvalMatch env (toSmallSt s) v pes err_v (toSmallRes r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ck env s e r h hck
    exact bigExpToSmallExpExpr ck env s e r h hck
  · intro ck env s es r h hck
    exact bigExpToSmallExpList ck env s es r h hck
  · intro ck env s v pes err_v r h hck
    exact bigExpToSmallExpMatch ck env s v pes err_v r h hck

end Flapjack.AltSemantics
