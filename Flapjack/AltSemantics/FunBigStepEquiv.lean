module

public import Flapjack.AltSemantics.Interp
public import Flapjack.EvaluateProps.BasicFacts
public import Flapjack.EvaluateProps.NoEval
public import Flapjack.NamespaceProps
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# `funBigStepEquivScript`: functional big-step semantics versus the relational one

Counterpart of `cakeml/semantics/alt_semantics/proofs/funBigStepEquivScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack Flapjack.AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
open Flapjack.EvaluateProps

/-- HOL `list_result_INJ` (`funBigStepEquivScript.sml:40-45`).
    Proof-length note: HOL's proof is 1 line; this port is about 14x that
    (14 own lines), because Lean splits both result constructors explicitly
    instead of using the HOL cases tactic. -/
@[hol "cakeml/semantics/alt_semantics/proofs/funBigStepEquivScript.sml"
  "list_result_INJ" 40]
theorem listResult_INJ {α β : Type} (x y : Result α β) :
    EvaluateHOL.listResult x = EvaluateHOL.listResult y ↔ x = y := by
  constructor
  · intro h
    cases x with
    | val v =>
      cases y with
      | val w => simpa [EvaluateHOL.listResult] using h
      | err e => simp [EvaluateHOL.listResult] at h
    | err e =>
      cases y with
      | val w => simp [EvaluateHOL.listResult] at h
      | err e' => simpa [EvaluateHOL.listResult] using h
  · intro h
    subst h
    rfl

private theorem runEvalList_single_eq {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (s : State σ) :
    runEvalList env [e] s =
      match runEval env e s with
      | (s', .val v) => (s', .val [v])
      | (s', .err err) => (s', .err err) := by
  obtain ⟨hLit, hRaise, hHandle, hCon, hVar, hFn, hApp, hLog, hIf, hMat,
    hLet, hLetrec, hTannot, hLannot, hNil, hCons, hMatchNil, hMatchCons⟩ :=
    (@runEvalDef σ σ σ σ σ σ σ σ σ σ σ σ σ σ σ σ σ)
  rw [hCons env e []]
  cases hrun : runEval env e s with
  | mk s' r =>
    cases r with
    | val v => simp [hNil env, resultBind, resultReturn, hrun]
    | err err => simp [hNil env, resultBind, resultReturn, hrun]

private theorem runEvalList_single_map {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (s : State σ) :
    runEvalList env [e] s =
      Prod.map id EvaluateHOL.listResult (runEval env e s) := by
  rw [runEvalList_single_eq]
  cases runEval env e s with
  | mk s' r =>
    cases r with
    | val v => simp [Prod.map, EvaluateHOL.listResult]
    | err err => simp [Prod.map, EvaluateHOL.listResult]

/-- HOL `evaluate_eq_run_eval_list` (`funBigStepEquivScript.sml:47-76`).
    Proof-length note: HOL's proof is 20 lines; this port is about 29.4x that
    with the private single-list helpers counted (570 own lines and 17 helper
    lines), because the HOL automation `prove_tac` is expanded into explicit
    constructor, error, clock, thunk and dynamic-Eval cases in Lean. -/
@[hol "cakeml/semantics/alt_semantics/proofs/funBigStepEquivScript.sml"
  "evaluate_eq_run_eval_list" 47]
theorem evaluateEqRunEvalList {σ : Type} :
    (∀ (s : State σ) (env : SemEnv Value) (e : List AstHOL.Exp),
      s.evalState = none →
        EvaluateHOL.evaluate s env e = runEvalList env e s) ∧
    ∀ (s : State σ) (env : SemEnv Value) (v : Value)
      (e : List (Pat × AstHOL.Exp)) (errv : Value),
      s.evalState = none →
        EvaluateHOL.evaluateMatch s env v e errv =
          Prod.map id EvaluateHOL.listResult (runEvalMatch env v e errv s) := by
  let P0 : State σ → SemEnv Value → List AstHOL.Exp → Prop := fun s env es =>
    s.evalState = none →
      EvaluateHOL.evaluate s env es = runEvalList env es s
  let P1 : State σ → SemEnv Value → Value → List (Pat × AstHOL.Exp) → Value →
      Prop := fun s env v rows errv =>
    s.evalState = none →
      EvaluateHOL.evaluateMatch s env v rows errv =
        Prod.map id EvaluateHOL.listResult (runEvalMatch env v rows errv s)
  let P2 : State σ → SemEnv Value → List Dec → Prop := fun _ _ _ => True
  obtain ⟨hLit, hRaise, hHandle, hCon, hVar, hFn, hApp, hLog, hIf, hMat,
    hLet, hLetrec, hTannot, hLannot, hNil, hCons, hMatchNil, hMatchCons⟩ :=
    (@runEvalDef σ σ σ σ σ σ Unit Unit σ σ σ σ σ σ σ σ σ)
  obtain ⟨hP0, hP1, _⟩ := EvaluateHOL.fullEvaluateInd (F := σ) P0 P1 P2 (by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s env hnone
      have hnil : runEvalList env [] s = (s, .val []) := by
        have := congrFun (hNil env) s
        simpa [resultReturn] using this
      simp [P0, EvaluateHOL.evaluate, hnil]
    · intro s env first second rest ih hnone
      obtain ⟨ihTail, ihHead⟩ := ih
      rw [EvaluateHOL.evaluate,
        (EvaluateHOL.fixClockEvaluate s env [first] []).1]
      rw [hCons env first (second :: rest)]
      cases hrun : EvaluateHOL.evaluate s env [first] with
      | mk middle res =>
        have hrunList : runEvalList env [first] s = (middle, res) := by
          rw [← ihHead hnone, hrun]
        rw [runEvalList_single_eq env first s] at hrunList
        cases hre : runEval env first s with
        | mk stv rv =>
          rw [hre] at hrunList
          cases rv with
          | err err =>
            injection hrunList with hmid hres
            rw [← hmid, ← hres]
            simp [hre, resultBind]
          | val v =>
            injection hrunList with hmid hres
            have hrun' : EvaluateHOL.evaluate s env [first] =
                (stv, .val [v]) := by
              rw [hrun, ← hmid, ← hres]
            have safe := (eval_no_eval_simulation (F := σ) none).1 s env
              [first] stv (.val [v]) ⟨hrun', hnone, by simp⟩
            have hTail : EvaluateHOL.evaluate stv env (second :: rest) =
                runEvalList env (second :: rest) stv :=
              ihTail stv (.val [v]) [v] ⟨hrun', rfl⟩ safe.1
            rw [← hmid, ← hres]
            cases htail : runEvalList env (second :: rest) stv with
            | mk s2 r2 =>
              cases r2 with
              | val tail =>
                simp [hre, resultBind, resultReturn, hTail, htail,
                  EvaluateHOL.headValue, holHd]
              | err err =>
                simp [hre, resultBind, resultReturn, hTail, htail]
    · intro s env lit hnone
      rw [EvaluateHOL.evaluate]
      rw [runEvalList_single_eq env (.lit lit) s]
      simp [hLit s env lit, hNil env, resultBind, resultReturn]
    · intro s env expr ih hnone
      rw [EvaluateHOL.evaluate, runEvalList_single_eq env (.raise expr) s,
        hRaise s env expr]
      rw [ih hnone, runEvalList_single_eq env expr s]
      cases hre : runEval env expr s with
      | mk st rv =>
        cases rv with
        | val v =>
          simp [hre, resultBind, resultRaise, resultReturn,
            EvaluateHOL.headValue, holHd]
        | err err =>
          simp [hre, resultBind, resultRaise, resultReturn]
    · intro s env expr rows ih hnone
      obtain ⟨ihMatch, ihHead⟩ := ih
      rw [EvaluateHOL.evaluate,
        (EvaluateHOL.fixClockEvaluate s env [expr] []).1,
        runEvalList_single_eq env (.handle expr rows) s,
        hHandle env expr rows]
      cases hrun : EvaluateHOL.evaluate s env [expr] with
      | mk middle res =>
        have hrunList : runEvalList env [expr] s = (middle, res) := by
          rw [← ihHead hnone, hrun]
        rw [runEvalList_single_eq env expr s] at hrunList
        cases hre : runEval env expr s with
        | mk stv rv =>
          rw [hre] at hrunList
          cases rv with
          | val v =>
            injection hrunList with hmid hres
            rw [← hmid, ← hres]
            simp [hre, resultBind, resultReturn]
          | err err =>
            cases err with
            | abort a =>
              injection hrunList with hmid hres
              rw [← hmid, ← hres]
              simp [hre, resultBind]
            | raise v =>
              injection hrunList with hmid hres
              have hrun' : EvaluateHOL.evaluate s env [expr] =
                  (stv, .err (.raise v)) := by
                rw [hrun, ← hmid, ← hres]
              have safe := (eval_no_eval_simulation (F := σ) none).1 s env
                [expr] stv (.err (.raise v))
                ⟨hrun', hnone, by simp⟩
              rw [← hmid, ← hres]
              by_cases hcan : canPmatchAll env.c stv.refs
                  (rows.map Prod.fst) v = true
              · simp only [hcan, ↓reduceIte]
                have hMatch := ihMatch stv (.err (.raise v)) (.raise v) v
                  ⟨hrun', rfl, rfl, hcan⟩ safe.1
                have hMatch' : EvaluateHOL.evaluateMatch stv env v rows v =
                    Prod.map id EvaluateHOL.listResult
                      (runEvalMatch env v rows v stv) := hMatch
                rw [hMatch']
                cases hrm : runEvalMatch env v rows v stv with
                | mk s2 r2 =>
                  cases r2 <;>
                    simp [hre, hcan, hrm, resultBind, resultReturn,
                      Prod.map, EvaluateHOL.listResult]
              · have hcan' : canPmatchAll env.c stv.refs
                    (rows.map Prod.fst) v = false := by
                  cases hb : canPmatchAll env.c stv.refs
                      (rows.map Prod.fst) v <;> simp_all
                simp [hre, hcan', resultBind, resultRaise,
                  EvaluateHOL.typeError, Prod.map, EvaluateHOL.listResult]
    · intro s env name args ih hnone
      cases name with
      | none =>
        rw [EvaluateHOL.evaluate,
          runEvalList_single_eq env (.con none args) s,
          hCon env none args]
        simp only [doConCheck, ↓reduceIte]
        cases hrun : EvaluateHOL.evaluate s env args.reverse with
        | mk stv res =>
          have hrunList : runEvalList env args.reverse s = (stv, res) := by
            rw [← ih (by simp [doConCheck]) hnone, hrun]
          cases res with
          | err err =>
            simp [hrunList, hrun, resultBind, resultReturn,
              EvaluateHOL.listResult, Prod.map, EvaluateHOL.typeError]
          | val vs =>
            simp [hrunList, hrun, resultBind, resultReturn,
              buildConv, EvaluateHOL.listResult, Prod.map]
      | some n =>
        rw [EvaluateHOL.evaluate,
          runEvalList_single_eq env (.con (some n) args) s,
          hCon env (some n) args]
        cases hl : nsLookup env.c n with
        | none =>
          simp [hl, doConCheck, EvaluateHOL.typeError, resultRaise,
            Prod.map, EvaluateHOL.listResult]
        | some entry =>
          rcases entry with ⟨l, t⟩
          simp only [hl]
          by_cases hlen : l = args.length
          · have hcheck : doConCheck env.c (some n) args.length = true := by
              simp [doConCheck, hl, hlen]
            rw [ite_eq_left hcheck]
            cases hrun : EvaluateHOL.evaluate s env args.reverse with
            | mk stv res =>
              have hrunList : runEvalList env args.reverse s = (stv, res) := by
                rw [← ih hcheck hnone, hrun]
              cases res with
              | err err =>
                rw [ite_eq_left hlen]
                simp [hrunList, hrun, resultBind, resultReturn,
                  EvaluateHOL.listResult, Prod.map, EvaluateHOL.typeError]
              | val vs =>
                rw [ite_eq_left hlen]
                simp [hrunList, hrun, resultBind, resultReturn, hl,
                  buildConv, EvaluateHOL.listResult, Prod.map]
          · have hcheck : doConCheck env.c (some n) args.length = false := by
              have hne : args.length ≠ l := fun h => hlen h.symm
              simp [doConCheck, hl, hne]
            rw [ite_eq_right (by simp [hcheck]), ite_eq_right hlen]
            simp [hl, hcheck, hlen, EvaluateHOL.typeError, resultRaise,
              resultBind, Prod.map, EvaluateHOL.listResult]
    · intro s env name hnone
      rw [EvaluateHOL.evaluate, runEvalList_single_eq env (.var name) s,
        hVar env name]
      cases hl : nsLookup env.v name with
      | none => simp [hl, resultRaise, EvaluateHOL.typeError]
      | some v => simp [hl, resultReturn]
    · intro s env name body hnone
      rw [EvaluateHOL.evaluate,
        runEvalList_single_eq env (.fn name body) s,
        hFn env name body]
      simp [resultReturn]
    · intro s env op args ih hnone
      obtain ⟨ihCall, ihEval, ihForce, ihArgs⟩ := ih
      rw [EvaluateHOL.evaluate,
        (EvaluateHOL.fixClockEvaluate s env args.reverse []).1,
        runEvalList_single_eq env (.app op args) s,
        hApp env op () () args]
      cases hrun : EvaluateHOL.evaluate s env args.reverse with
      | mk middle res =>
        have hrunList : runEvalList env args.reverse s = (middle, res) := by
          rw [← ihArgs hnone, hrun]
        cases res with
        | err err =>
          have hrunErr : EvaluateHOL.evaluate s env args.reverse =
              (middle, .err err) := hrun
          have hlistErr : runEvalList env args.reverse s = (middle, .err err) := by
            rw [hrunList]
          simp [hrunErr, hlistErr, resultBind, resultReturn,
            EvaluateHOL.listResult, Prod.map]
        | val reversed =>
          have hrunVal : EvaluateHOL.evaluate s env args.reverse =
              (middle, .val reversed) := hrun
          have hlistVal : runEvalList env args.reverse s =
              (middle, .val reversed) := by
            rw [hrunList]
          have safe := (eval_no_eval_simulation (F := σ) none).1 s env
            args.reverse middle (.val reversed)
            ⟨hrunVal, hnone, by simp⟩
          dsimp only
          simp only [hrunVal, hlistVal, resultBind, getStore]
          cases hclass : getOpClass op with
          | evalOp =>
            have hdo : EvaluateHOL.doEvalRes
                  (β := Value) reversed.reverse middle =
                (middle, .err (.abort .typeError)) := by
              simp [EvaluateHOL.doEvalRes, doEval, safe.1]
            simp [hclass, hdo, EvaluateHOL.fixClock, EvaluateHOL.typeError,
              resultRaise, EvaluateHOL.listResult, Prod.map]
          | funApp =>
            simp only [hclass]
            cases hdo : doOpApp reversed.reverse with
            | none =>
              simp [hclass, hdo, EvaluateHOL.typeError, resultRaise,
                EvaluateHOL.listResult, Prod.map]
            | some pair =>
              rcases pair with ⟨callEnv, body⟩
              dsimp only
              by_cases hzero : middle.clock = 0
              · simp only [hzero, ↓reduceIte]
                simp [hclass, hdo, decClock, hzero, resultBind,
                  EvaluateHOL.timeoutError, EvaluateHOL.listResult, Prod.map]
              · rw [ite_eq_right hzero]
                have hbody := ihCall middle (.val reversed) reversed
                  (callEnv, body) callEnv body
                  ⟨hrunVal, rfl, hclass, hdo, rfl, hzero⟩
                  (by simp [EvaluateHOL.decClock, safe.1])
                have hdec : ({ middle with clock := middle.clock - 1 } : State σ) =
                    EvaluateHOL.decClock middle := rfl
                rw [hbody, runEvalList_single_eq callEnv body
                  (EvaluateHOL.decClock middle)]
                cases hrunBody : runEval callEnv body
                    (EvaluateHOL.decClock middle) with
                | mk s2 r2 =>
                  cases r2 <;>
                    simp [hclass, hdo, hzero, hrunBody, hdec, decClock,
                      resultBind, resultReturn,
                      EvaluateHOL.listResult, Prod.map]
          | force =>
            simp only [hclass]
            cases hthunk : destThunk reversed.reverse middle.refs with
            | badRef =>
              simp [hclass, hthunk, EvaluateHOL.typeError, resultRaise,
                EvaluateHOL.listResult, Prod.map]
            | notThunk =>
              simp [hclass, hthunk, EvaluateHOL.typeError, resultRaise,
                EvaluateHOL.listResult, Prod.map]
            | isThunk mode thunk =>
              cases mode with
              | evaluated =>
                simp [hclass, hthunk, resultReturn,
                  EvaluateHOL.listResult, Prod.map]
              | notEvaluated =>
                cases hdo : doOpApp [thunk, .conv none []] with
                | none =>
                  simp [hclass, hthunk, hdo, EvaluateHOL.typeError,
                    resultRaise, EvaluateHOL.listResult, Prod.map]
                | some pair =>
                  rcases pair with ⟨callEnv, body⟩
                  simp only [hdo]
                  by_cases hzero : middle.clock = 0
                  · simp only [hzero, ↓reduceIte]
                    simp [hclass, hthunk, hdo, decClock, hzero, resultBind,
                      EvaluateHOL.timeoutError, EvaluateHOL.listResult,
                      Prod.map]
                  · rw [ite_eq_right hzero]
                    have hbody := ihForce middle (.val reversed) reversed
                      .notEvaluated thunk (callEnv, body) callEnv body
                      ⟨hrunVal, rfl, hclass, hthunk, rfl, hdo, rfl,
                        hzero⟩
                      (by simp [EvaluateHOL.decClock, safe.1])
                    have hdec : ({ middle with clock := middle.clock - 1 } : State σ) =
                        EvaluateHOL.decClock middle := rfl
                    rw [hbody, runEvalList_single_eq callEnv body
                      (EvaluateHOL.decClock middle)]
                    cases hrunBody : runEval callEnv body
                        (EvaluateHOL.decClock middle) with
                    | mk s2 r2 =>
                      cases r2 with
                      | err err =>
                        simp [hclass, hthunk, hdo, hzero, hrunBody, hdec,
                          decClock, resultBind, resultReturn,
                          EvaluateHOL.listResult, Prod.map]
                      | val v2 =>
                        cases hupd : updateThunk reversed.reverse s2.refs
                            [v2] with
                        | none =>
                          simp [hclass, hthunk, hdo, hzero, hrunBody, hdec,
                            hupd, decClock, resultBind, getStore, setStore,
                            resultReturn, resultRaise,
                            EvaluateHOL.typeError, EvaluateHOL.listResult,
                            Prod.map]
                        | some refs =>
                          simp [hclass, hthunk, hdo, hzero, hrunBody, hdec,
                            hupd, decClock, resultBind, getStore, setStore,
                            resultReturn, resultRaise,
                            EvaluateHOL.listResult, Prod.map]
          | simple =>
            simp only [hclass]
            cases hdo : doApp (middle.refs, middle.ffi) op reversed.reverse with
            | none =>
              simp [hclass, hdo, EvaluateHOL.typeError, resultRaise,
                EvaluateHOL.listResult, Prod.map]
            | some output =>
              rcases output with ⟨⟨refs, ffi⟩, r⟩
              cases r with
              | val v =>
                simp [hclass, hdo, resultBind, setStore, resultReturn,
                  EvaluateHOL.listResult, Prod.map]
              | err err =>
                simp [hclass, hdo, resultBind, setStore, resultReturn,
                  EvaluateHOL.listResult, Prod.map]
    · intro s env op first second ih hnone
      obtain ⟨ihBody, ihHead⟩ := ih
      rw [EvaluateHOL.evaluate,
        (EvaluateHOL.fixClockEvaluate s env [first] []).1,
        runEvalList_single_eq env (.log op first second) s,
        hLog env op first second]
      cases hrun : EvaluateHOL.evaluate s env [first] with
      | mk middle res =>
        have hrunList : runEvalList env [first] s = (middle, res) := by
          rw [← ihHead hnone, hrun]
        rw [runEvalList_single_eq env first s] at hrunList
        cases hre : runEval env first s with
        | mk stv rv =>
          rw [hre] at hrunList
          cases rv with
          | err err =>
            injection hrunList with hmid hres
            rw [← hmid, ← hres]
            simp [hre, resultBind]
          | val v =>
            injection hrunList with hmid hres
            have hrun' : EvaluateHOL.evaluate s env [first] =
                (stv, .val [v]) := by
              rw [hrun, ← hmid, ← hres]
            have safe := (eval_no_eval_simulation (F := σ) none).1 s env
              [first] stv (.val [v]) ⟨hrun', hnone, by simp⟩
            rw [← hmid, ← hres]
            dsimp only
            simp only [EvaluateHOL.headValue, holHd]
            cases hlog : doLog op v second with
            | none =>
              simp [hre, hlog, resultBind, resultRaise,
                EvaluateHOL.typeError, EvaluateHOL.listResult, Prod.map]
            | some selection =>
              cases selection with
              | val w =>
                simp [hre, hlog, resultBind, resultReturn,
                  EvaluateHOL.listResult, Prod.map]
              | exp branch =>
                have hBody := ihBody stv (.val [v]) [v] (.exp branch) branch
                  ⟨hrun', rfl, hlog, rfl⟩ safe.1
                simp only [hlog]
                rw [hBody, runEvalList_single_map]
                cases hrunb : runEval env branch stv with
                | mk s2 r2 =>
                  cases r2 <;>
                    simp [hre, hlog, hrunb, resultBind, resultReturn,
                      Prod.map, EvaluateHOL.listResult]
    · intro s env cond yes no ih hnone
      obtain ⟨ihBody, ihHead⟩ := ih
      rw [EvaluateHOL.evaluate,
        (EvaluateHOL.fixClockEvaluate s env [cond] []).1,
        runEvalList_single_eq env (.if_ cond yes no) s,
        hIf env cond yes no]
      cases hrun : EvaluateHOL.evaluate s env [cond] with
      | mk middle res =>
        have hrunList : runEvalList env [cond] s = (middle, res) := by
          rw [← ihHead hnone, hrun]
        rw [runEvalList_single_eq env cond s] at hrunList
        cases hre : runEval env cond s with
        | mk stv rv =>
          rw [hre] at hrunList
          cases rv with
          | err err =>
            injection hrunList with hmid hres
            rw [← hmid, ← hres]
            simp [hre, resultBind]
          | val v =>
            injection hrunList with hmid hres
            have hrun' : EvaluateHOL.evaluate s env [cond] =
                (stv, .val [v]) := by
              rw [hrun, ← hmid, ← hres]
            have safe := (eval_no_eval_simulation (F := σ) none).1 s env
              [cond] stv (.val [v]) ⟨hrun', hnone, by simp⟩
            rw [← hmid, ← hres]
            dsimp only
            simp only [EvaluateHOL.headValue, holHd]
            cases hif : doIf v yes no with
            | none =>
              simp [hre, hif, resultBind, resultRaise,
                EvaluateHOL.typeError, EvaluateHOL.listResult, Prod.map]
            | some branch =>
              have hBody := ihBody stv (.val [v]) [v] branch
                ⟨hrun', rfl, hif⟩ safe.1
              simp only [hif]
              rw [hBody, runEvalList_single_map]
              cases hrunb : runEval env branch stv with
              | mk s2 r2 =>
                cases r2 <;>
                  simp [hre, hif, hrunb, resultBind, resultReturn,
                    Prod.map, EvaluateHOL.listResult]
    · intro s env expr rows ih hnone
      obtain ⟨ihMatch, ihHead⟩ := ih
      rw [EvaluateHOL.evaluate,
        (EvaluateHOL.fixClockEvaluate s env [expr] []).1,
        runEvalList_single_eq env (.mat expr rows) s,
        hMat env expr rows]
      cases hrun : EvaluateHOL.evaluate s env [expr] with
      | mk middle res =>
        have hrunList : runEvalList env [expr] s = (middle, res) := by
          rw [← ihHead hnone, hrun]
        rw [runEvalList_single_eq env expr s] at hrunList
        cases hre : runEval env expr s with
        | mk stv rv =>
          rw [hre] at hrunList
          cases rv with
          | err err =>
            injection hrunList with hmid hres
            rw [← hmid, ← hres]
            simp [hre, resultBind]
          | val v =>
            injection hrunList with hmid hres
            have hrun' : EvaluateHOL.evaluate s env [expr] =
                (stv, .val [v]) := by
              rw [hrun, ← hmid, ← hres]
            have safe := (eval_no_eval_simulation (F := σ) none).1 s env
              [expr] stv (.val [v]) ⟨hrun', hnone, by simp⟩
            rw [← hmid, ← hres]
            dsimp only
            simp only [EvaluateHOL.headValue, holHd]
            by_cases hcan : canPmatchAll env.c stv.refs
                (rows.map Prod.fst) v = true
            · simp only [hcan, ↓reduceIte]
              have hMatch := ihMatch stv (.val [v]) [v]
                ⟨hrun', rfl,
                  by simpa [EvaluateHOL.headValue, holHd] using hcan⟩ safe.1
              have hMatch' : EvaluateHOL.evaluateMatch stv env v rows bindExnV =
                  Prod.map id EvaluateHOL.listResult
                    (runEvalMatch env v rows bindExnV stv) := hMatch
              rw [hMatch']
              cases hrm : runEvalMatch env v rows bindExnV stv with
              | mk s2 r2 =>
                cases r2 <;>
                  simp [hre, hcan, hrm, resultBind, getStore,
                    resultReturn, Prod.map, EvaluateHOL.listResult]
            · have hcan' : canPmatchAll env.c stv.refs
                  (rows.map Prod.fst) v = false := by
                cases hb : canPmatchAll env.c stv.refs
                    (rows.map Prod.fst) v <;> simp_all
              simp [hre, hcan', resultBind, getStore, resultRaise,
                EvaluateHOL.typeError, Prod.map, EvaluateHOL.listResult]
    · intro s env name bound body ih hnone
      obtain ⟨ihTail, ihHead⟩ := ih
      rw [EvaluateHOL.evaluate,
        (EvaluateHOL.fixClockEvaluate s env [bound] []).1,
        runEvalList_single_eq env (.let_ name bound body) s,
        hLet env name bound body]
      cases hrun : EvaluateHOL.evaluate s env [bound] with
      | mk middle res =>
        have hrunList : runEvalList env [bound] s = (middle, res) := by
          rw [← ihHead hnone, hrun]
        rw [runEvalList_single_eq env bound s] at hrunList
        cases hre : runEval env bound s with
        | mk stv rv =>
          rw [hre] at hrunList
          cases rv with
          | err err =>
            injection hrunList with hmid hres
            rw [← hmid, ← hres]
            simp [hre, resultBind]
          | val v =>
            injection hrunList with hmid hres
            have hrun' : EvaluateHOL.evaluate s env [bound] =
                (stv, .val [v]) := by
              rw [hrun, ← hmid, ← hres]
            have safe := (eval_no_eval_simulation (F := σ) none).1 s env
              [bound] stv (.val [v]) ⟨hrun', hnone, by simp⟩
            let env' : SemEnv Value :=
              { env with v := nsOptBind name v env.v }
            have hTail : EvaluateHOL.evaluate stv env' [body] =
                runEvalList env' [body] stv := by
              simpa [env', EvaluateHOL.headValue, holHd] using
                (ihTail stv (.val [v]) [v] ⟨hrun', rfl⟩ safe.1)
            rw [← hmid, ← hres]
            dsimp only
            simp only [EvaluateHOL.headValue, holHd]
            change EvaluateHOL.evaluate stv env' [body] = _
            rw [hTail, runEvalList_single_eq env' body stv]
            cases hrun2 : runEval env' body stv with
            | mk s2 r2 =>
              cases r2 with
              | val w =>
                simp [hrun2, env', hre, resultBind, resultReturn,
                  EvaluateHOL.headValue, holHd]
              | err err =>
                simp [hrun2, env', hre, resultBind, resultReturn]
    · intro s env funs body ih hnone
      rw [EvaluateHOL.evaluate,
        runEvalList_single_eq env (.letrec funs body) s,
        hLetrec env funs body]
      by_cases hd : (funs.map Prod.fst).Nodup
      · rw [ite_eq_left hd, ite_eq_left hd]
        have hrec := ih hd hnone
        rw [hrec, runEvalList_single_eq
          { env with v := buildRecEnv funs env env.v } body s]
      · rw [ite_eq_right hd, ite_eq_right hd]
        simp [EvaluateHOL.typeError, resultRaise]
    · intro s env expr typ ih hnone
      rw [EvaluateHOL.evaluate, ih hnone,
        runEvalList_single_eq env expr s,
        runEvalList_single_eq env (.tannot expr typ) s, hTannot env typ expr]
    · intro s env expr loc ih hnone
      rw [EvaluateHOL.evaluate, ih hnone,
        runEvalList_single_eq env expr s,
        runEvalList_single_eq env (.lannot expr loc) s, hLannot env loc expr]
    · intro s env x err hnone
      rw [EvaluateHOL.evaluateMatch,
        hMatchNil env x err]
      simp [resultRaise, EvaluateHOL.listResult, Prod.map]
    · intro s env x pat expr rows err ih hnone
      obtain ⟨ihBody, ihRest⟩ := ih
      rw [EvaluateHOL.evaluateMatch, hMatchCons env x pat expr rows err]
      simp only [resultBind, getStore]
      by_cases hdist : (patBindings pat).Nodup
      · simp only [hdist, ↓reduceIte]
        cases hp : pmatch env.c s.refs pat x [] with
        | typeError =>
          simp [hp, EvaluateHOL.typeError, resultRaise,
            EvaluateHOL.listResult, Prod.map]
        | noMatch =>
          have hRest := ihRest ⟨hdist, hp⟩ hnone
          simpa [hp] using hRest
        | «match» bindings =>
          have hBody := ihBody bindings ⟨hdist, hp⟩ hnone
          simp only [hp]
          rw [hBody, runEvalList_single_map]
      · simp only [hdist, ↓reduceIte, EvaluateHOL.typeError, resultRaise,
          EvaluateHOL.listResult, Prod.map]
        rfl
    · simp [P2]
    · simp [P2]
    · simp [P2]
    · simp [P2]
    · simp [P2]
    · simp [P2]
    · simp [P2]
    · simp [P2]
    · simp [P2]
    · simp [P2])
  exact ⟨fun s env es => hP0 s env es, fun s env v rows err => hP1 s env v rows err⟩

private theorem prodMapListResult_pair {σ : Type} {st st' : State σ}
    {r r' : Result Value Value}
    (h : Prod.map id EvaluateHOL.listResult (st, r) =
      (st', EvaluateHOL.listResult r')) : (st, r) = (st', r') := by
  simp only [Prod.map, id_eq] at h
  injection h with hst hres
  exact Prod.ext hst ((listResult_INJ r r').mp hres)

private theorem prodMapListResult_iff {σ : Type} (st : State σ)
    (res : Result Value Value) (s' : State σ) (r : Result Value Value) :
    Prod.map id EvaluateHOL.listResult (st, res) =
      (s', EvaluateHOL.listResult r) ↔ (st, res) = (s', r) := by
  constructor
  · intro h
    exact prodMapListResult_pair h
  · intro h
    rw [h]
    simp [Prod.map]

/-- HOL `functional_evaluate_list` (`funBigStepEquivScript.sml:78-83`).
    Proof-length note: HOL's proof is 1 line; this port is about 12x that
    (12 own lines), because Lean expands both directions of the biconditional
    and the chosen interpreter equality explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/funBigStepEquivScript.sml"
  "functional_evaluate_list" 78]
theorem functionalEvaluateList {σ : Type} (s : State σ) (env : SemEnv Value)
    (es : List AstHOL.Exp) (s' : State σ)
    (r : Result (List Value) Value) :
    s.evalState = none →
      (EvaluateHOL.evaluate s env es = (s', r) ↔
        BigStepEvaluateList true env s es (s', r)) := by
  intro hnone
  constructor
  · intro h
    have hr : runEvalList env es s = (s', r) := by
      rw [← (evaluateEqRunEvalList (σ := σ)).1 s env es hnone]
      exact h
    exact (evaluateRunEvalList env es (s', r) s).mpr hr
  · intro h
    have hr : runEvalList env es s = (s', r) :=
      (evaluateRunEvalList env es (s', r) s).mp h
    rw [(evaluateEqRunEvalList (σ := σ)).1 s env es hnone]
    exact hr

/-- HOL `functional_evaluate_match`
    (`funBigStepEquivScript.sml:85-91`).
    Proof-length note: HOL's proof is 1 line; this port is about 20x that with
    the private product-map injectivity helper counted (17 own lines and 3
    helper lines), because Lean unpacks the paired chosen result and applies
    list-result injectivity explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/funBigStepEquivScript.sml"
  "functional_evaluate_match" 85]
theorem functionalEvaluateMatch {σ : Type} (s : State σ) (env : SemEnv Value)
    (v : Value) (pes : List (Pat × AstHOL.Exp)) (errv : Value)
    (s' : State σ) (r : Result Value Value) :
    s.evalState = none →
      (EvaluateHOL.evaluateMatch s env v pes errv =
          (s', EvaluateHOL.listResult r) ↔
        BigStepEvaluateMatch true env s v pes errv (s', r)) := by
  intro hnone
  constructor
  · intro h
    have hEq := (evaluateEqRunEvalList (σ := σ)).2 s env v pes errv hnone
    rw [hEq] at h
    cases hrm : runEvalMatch env v pes errv s with
    | mk st res =>
      rw [hrm] at h
      have hpair : (st, res) = (s', r) := prodMapListResult_pair h
      have hrun : runEvalMatch env v pes errv s = (s', r) := hrm.trans hpair
      exact (evaluateRunEvalMatch env v pes (s', r) errv s).mpr hrun
  · intro h
    rw [(evaluateEqRunEvalList (σ := σ)).2 s env v pes errv hnone]
    have hr : runEvalMatch env v pes errv s = (s', r) :=
      (evaluateRunEvalMatch env v pes (s', r) errv s).mp h
    rw [hr]
    rfl

/-- HOL `functional_evaluate`
    (`funBigStepEquivScript.sml:124-131`).
    Proof-length note: HOL's proof is 3 lines; this port is about 10.3x that
    with the private list-result and single-run helpers counted (5 own lines
    and 26 helper lines), because Lean rewrites the singleton evaluation to
    the paired chosen result explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/funBigStepEquivScript.sml"
  "functional_evaluate" 124]
theorem functionalEvaluate {σ : Type} (s : State σ) (env : SemEnv Value)
    (e : AstHOL.Exp) (s' : State σ) (r : Result Value Value) :
    s.evalState = none →
      (BigStepEvaluate true env s e (s', r) ↔
        EvaluateHOL.evaluate s env [e] = (s', EvaluateHOL.listResult r)) := by
  intro hnone
  rw [(evaluateEqRunEvalList (σ := σ)).1 s env [e] hnone,
    runEvalList_single_map]
  exact ((prodMapListResult_iff (runEval env e s).1 (runEval env e s).2
    s' r).trans (evaluateRunEval env e (s', r) s).symm).symm

private theorem runEvalDecs_single_eq {σ : Type} (env : SemEnv Value)
    (d : Dec) (s : State σ) :
    runEvalDecs env s [d] = runEvalDec env s d := by
  simp only [runEvalDecs]
  cases runEvalDec env s d with
  | mk s' r =>
    cases r with
    | val e => simp [combineDecResult, nsAppend_nsEmpty]
    | err e => simp

private theorem runEvalDecs_cons_eq {σ : Type} (env : SemEnv Value)
    (st : State σ) (d : Dec) (ds : List Dec) :
    runEvalDecs env st (d :: ds) =
      match runEvalDec env st d with
      | (st', .val env') =>
          match runEvalDecs (extendDecEnv env' env) st' ds with
          | (st'', r) => (st'', combineDecResult env' r)
      | (st', .err err) => (st', .err err) := by
  simp only [runEvalDecs]
  rfl

/-- HOL `evaluate_decs_eq_run_eval_decs`
    (`funBigStepEquivScript.sml:93-114`).
    Proof-length note: HOL's proof is 16 lines; this port is about 12.6x that
    with the private recursive-clause helper lemmas counted (172 own lines and
    29 helper lines), because Lean spells out the ten declaration clauses and
    their guards, state updates and error cases explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/funBigStepEquivScript.sml"
  "evaluate_decs_eq_run_eval_decs" 93]
theorem evaluateDecsEqRunEvalDecs {σ α β γ : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (decs : List Dec)
      (_r : α) (_tds : β) (_s' : γ),
      s.evalState = none →
        EvaluateHOL.evaluateDecs s env decs = runEvalDecs env s decs := by
  let P2 : State σ → SemEnv Value → List Dec → Prop := fun s env ds =>
    s.evalState = none →
      EvaluateHOL.evaluateDecs s env ds = runEvalDecs env s ds
  obtain ⟨_, _, hP2⟩ := EvaluateHOL.fullEvaluateInd (F := σ)
    (fun _ _ _ => True) (fun _ _ _ _ _ => True) P2 (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · intro s env hnone
        simp [P2, EvaluateHOL.evaluateDecs, runEvalDecs]
        rfl
      · intro s env first second rest ih hnone
        obtain ⟨ihTail, ihHead⟩ := ih
        rw [EvaluateHOL.evaluateDecs,
          (EvaluateHOL.fixClockEvaluate s env [] [first]).2,
          runEvalDecs_cons_eq]
        have hHeadEq : EvaluateHOL.evaluateDecs s env [first] =
            runEvalDec env s first := by
          rw [ihHead hnone, runEvalDecs_single_eq]
        rw [hHeadEq]
        cases hrun : runEvalDec env s first with
        | mk stv res =>
          dsimp only
          cases res with
          | err err =>
            simp [hrun]
          | val inner =>
            dsimp only
            have hrunEval : EvaluateHOL.evaluateDecs s env [first] =
                (stv, .val inner) := by
              rw [hHeadEq, hrun]
            have safe := (eval_no_eval_simulation (F := σ) none).2.2 s env
              [first] stv (.val inner) ⟨hrunEval, hnone, by simp⟩
            have htail := ihTail stv (.val inner) inner
              ⟨hrunEval, rfl⟩ safe.1
            cases htailRun : EvaluateHOL.evaluateDecs stv
                (extendDecEnv inner env) (second :: rest) with
            | mk s2 r2 =>
              have htailRun' : runEvalDecs (extendDecEnv inner env) stv
                  (second :: rest) = (s2, r2) := by
                rw [← htail, htailRun]
              rw [htailRun']
      · intro s env locs pat expr ih hnone
        rw [runEvalDecs_single_eq]
        simp only [EvaluateHOL.evaluateDecs, runEvalDec]
        by_cases hcond : (decide (patBindings pat).Nodup &&
            everyExp (oneConCheck env.c) expr) = true
        · have hcond' : (patBindings pat).Nodup ∧
              everyExp (oneConCheck env.c) expr = true := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
          rw [ite_eq_left hcond]
          simp only [hcond', ↓reduceIte]
          have hsingle := (evaluateEqRunEvalList (σ := σ)).1 s env
            [expr] hnone
          rw [hsingle, runEvalList_single_map]
          cases hrun : runEval env expr s with
          | mk stv rv =>
            cases rv with
            | err err =>
              simp [hrun, Prod.map, EvaluateHOL.listResult,
                EvaluateHOL.typeError, resultRaise]
            | val v =>
              simp only [Prod.map, id_eq, EvaluateHOL.listResult]
              cases hpm : pmatch env.c stv.refs pat v [] with
              | noMatch =>
                simp [hrun, hpm, EvaluateHOL.headValue, holHd]
              | typeError =>
                simp [hrun, hpm, EvaluateHOL.headValue, holHd,
                  EvaluateHOL.typeError]
              | «match» bindings =>
                simp [hrun, hpm, EvaluateHOL.headValue, holHd]
        · have hcond' : ¬ ((patBindings pat).Nodup ∧
              everyExp (oneConCheck env.c) expr = true) := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
          rw [ite_eq_right hcond]
          simp only [hcond', ↓reduceIte]
          simp [EvaluateHOL.typeError, runEvalDec]
      · intro s env locs funs hnone
        rw [EvaluateHOL.evaluateDecs, runEvalDecs_single_eq]
        simp only [runEvalDec]
        by_cases hcond : (decide (funs.map Prod.fst).Nodup &&
            funs.all (fun (_, _, e) => everyExp (oneConCheck env.c) e)) = true
        · have hcond' : (funs.map Prod.fst).Nodup ∧
              funs.all (fun (_, _, e) =>
                everyExp (oneConCheck env.c) e) = true := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
          rw [ite_eq_left hcond]
          simp only [hcond', ↓reduceIte]
          simp [EvaluateHOL.typeError]
        · have hcond' : ¬ ((funs.map Prod.fst).Nodup ∧
              funs.all (fun (_, _, e) =>
                everyExp (oneConCheck env.c) e) = true) := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
          rw [ite_eq_right hcond]
          simp only [hcond', ↓reduceIte]
          simp [EvaluateHOL.typeError]
      · intro s env locs types hnone
        rw [EvaluateHOL.evaluateDecs, runEvalDecs_single_eq]
        simp only [runEvalDec]
        by_cases hcond : types.all checkDupCtors = true
        · rw [ite_eq_left hcond]
          simp [hcond, EvaluateHOL.typeError]
        · rw [ite_eq_right hcond]
          simp [hcond, EvaluateHOL.typeError]
      · intro s env locs vars name typ hnone
        rw [runEvalDecs_single_eq]
        simp only [EvaluateHOL.evaluateDecs, runEvalDec]
        rfl
      · intro s env name hnone
        rw [EvaluateHOL.evaluateDecs, runEvalDecs_single_eq]
        simp only [runEvalDec]
        cases hdecl : declareEnv s.evalState env with
        | none =>
          simp [hdecl, EvaluateHOL.typeError]
        | some pair =>
          rcases pair with ⟨value, evalState⟩
          simp [hdecl]
      · intro s env locs name types hnone
        rw [EvaluateHOL.evaluateDecs, runEvalDecs_single_eq]
        simp [runEvalDec]
      · intro s env name decs ih hnone
        rw [runEvalDecs_single_eq]
        simp only [EvaluateHOL.evaluateDecs, runEvalDec]
        have hDecs := ih hnone
        cases hrun : EvaluateHOL.evaluateDecs s env decs with
        | mk stv res =>
          have hrun' : runEvalDecs env s decs = (stv, res) := by
            rw [← hDecs, hrun]
          cases res with
          | err err =>
            simp [hrun, hrun', EvaluateHOL.typeError]
          | val inner =>
            simp [hrun, hrun']
      · intro s env localDecs decs ih hnone
        obtain ⟨ihTail, ihHead⟩ := ih
        rw [EvaluateHOL.evaluateDecs, runEvalDecs_single_eq]
        simp only [runEvalDec]
        rw [(EvaluateHOL.fixClockEvaluate s env [] localDecs).2]
        have hHeadEq : EvaluateHOL.evaluateDecs s env localDecs =
            runEvalDecs env s localDecs := ihHead hnone
        cases hrun : EvaluateHOL.evaluateDecs s env localDecs with
        | mk stv res =>
          have hrun' : runEvalDecs env s localDecs = (stv, res) := by
            rw [← hHeadEq, hrun]
          cases res with
          | err err =>
            simp [hrun, hrun', EvaluateHOL.typeError]
          | val inner =>
            have safe := (eval_no_eval_simulation (F := σ) none).2.2 s env
              localDecs stv (.val inner) ⟨hrun, hnone, by simp⟩
            have htail := ihTail stv (.val inner) inner
              ⟨hrun, rfl⟩ safe.1
            simp [hrun, hrun', htail])
  intro s env decs _r _tds _s' hnone
  exact hP2 s env decs hnone

/-- HOL `functional_evaluate_decs`
    (`funBigStepEquivScript.sml:116-122`).
    Proof-length note: HOL's proof is 1 line; this port is about 12x that
    (12 own lines), because Lean expands both directions of the biconditional
    and the chosen declaration-interpreter equality explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/funBigStepEquivScript.sml"
  "functional_evaluate_decs" 116]
theorem functionalEvaluateDecs {σ : Type} (s : State σ) (env : SemEnv Value)
    (decs : List Dec) (s' : State σ) (r : Result (SemEnv Value) Value) :
    s.evalState = none →
      (EvaluateHOL.evaluateDecs s env decs = (s', r) ↔
        BigStepEvaluateDecs true env s decs (s', r)) := by
  intro hnone
  have hEq := evaluateDecsEqRunEvalDecs (σ := σ) (α := Unit) (β := Unit)
    (γ := Unit) s env decs () () () hnone
  constructor
  · intro h
    have hr : runEvalDecs env s decs = (s', r) := hEq.symm.trans h
    exact (evaluateDecsRunEvalDecs env decs (s', r) s).mpr hr
  · intro h
    have hr : runEvalDecs env s decs = (s', r) :=
      (evaluateDecsRunEvalDecs env decs (s', r) s).mp h
    rw [hEq]
    exact hr

end Flapjack.AltSemantics
