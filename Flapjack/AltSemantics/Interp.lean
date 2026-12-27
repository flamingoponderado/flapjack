module

public import Flapjack.AltSemantics.BigClock.Decs
public import Flapjack.AltSemantics.Determ
public import Flapjack.SemanticPrimitivesProps.Declarations
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# `interpScript`: functional big-step interpreter from the relational semantics

Counterpart of `cakeml/semantics/alt_semantics/proofs/interpScript.sml`.
The chosen result functions come from totality and determinism of the clocked
big-step relation; the result-state monad helpers mirror the source.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-- HOL `result_bind_def` (`interpScript.sml:82-89`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "result_bind_def" 82]
def resultBind {α β σ : Type}
    (x : State σ → State σ × Result α Value)
    (f : α → State σ → State σ × Result β Value) :
    State σ → State σ × Result β Value :=
  fun s => match x s with
  | (s, .val v) => f v s
  | (s, .err err) => (s, .err err)

/-- HOL `result_return_def` (`interpScript.sml:90-93`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "result_return_def" 90]
def resultReturn {σ α β : Type} (x : α) :
    σ → σ × Result α β :=
  fun s => (s, .val x)

/-- HOL `result_raise_def` (`interpScript.sml:94-97`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "result_raise_def" 94]
def resultRaise {σ α β : Type} (err : ErrorResult β) :
    σ → σ × Result α β :=
  fun s => (s, .err err)

/-- HOL `get_store_def` (`interpScript.sml:98-101`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "get_store_def" 98]
def getStore {σ : Type} :
    State σ → State σ × Result (State σ) Value :=
  fun s => (s, .val s)

/-- HOL `set_store_def` (`interpScript.sml:102-105`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "set_store_def" 102]
def setStore {σ : Type} (s : State σ) :
    State σ → State σ × Result Unit Value :=
  fun _ => (s, .val ())

/-- HOL `dec_clock_def` (`interpScript.sml:106-111`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "dec_clock_def" 106]
def decClock {σ : Type} :
    State σ → State σ × Result Unit Value :=
  fun s =>
    if s.clock = 0 then (s, .err (.abort .timeoutError))
    else ({ s with clock := s.clock - 1 }, .val ())

/-- HOL `remove_lambda_pair` (`interpScript.sml:122-128`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "remove_lambda_pair" 122]
theorem removeLambdaPair {α β γ : Type} (f : β → γ → α) (z : β × γ) :
    (fun p : β × γ => match p with | (x, y) => f x y) z =
      f (Prod.fst z) (Prod.snd z) := by
  rcases z with ⟨x, y⟩
  rfl

set_option linter.unusedVariables false in
/-- HOL `fst_lem` (`interpScript.sml:129-136`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "fst_lem" 129]
theorem fstTriple {α β γ : Type} :
    (Prod.fst : (α × β × γ) → α) =
      fun ((x : α), (y : β), (z : γ)) => x :=
  rfl

/-- HOL `getOpClass_opClass` (`interpScript.sml:139-145`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "getOpClass_opClass" 139]
theorem getOpClassOpClass (op : Op) :
    (getOpClass op = .funApp ↔ BigStepOpClass op .funApp) ∧
    (getOpClass op = .simple ↔ BigStepOpClass op .simple) ∧
    (getOpClass op = .force ↔ BigStepOpClass op .force) := by
  cases op
  all_goals grind [getOpClass, BigStepOpClass]

private theorem evalResultExists {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (st : State σ) :
    ∃ r : State σ × Result Value Value,
      BigStepEvaluate true env st e r := by
  obtain ⟨s', r, h⟩ := bigClockedTotal st env e
  exact ⟨(s', r), h⟩

/-- HOL `run_eval` (the function introduced by `run_eval_spec`). -/
noncomputable def runEval {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (st : State σ) : State σ × Result Value Value :=
  Classical.choose (evalResultExists env e st)

private theorem runEval_spec_single {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (st : State σ) :
    BigStepEvaluate true env st e (runEval env e st) :=
  Classical.choose_spec (evalResultExists env e st)

/-- HOL `run_eval_list` (introduced by `run_eval_spec`). -/
noncomputable def runEvalList {σ : Type} (env : SemEnv Value)
    (es : List AstHOL.Exp) (st : State σ) :
    State σ × Result (List Value) Value :=
  Classical.choose (bigClockedListTotal es env st)

private theorem runEvalList_spec_single {σ : Type} (env : SemEnv Value)
    (es : List AstHOL.Exp) (st : State σ) :
    BigStepEvaluateList true env st es (runEvalList env es st) :=
  Classical.choose_spec (bigClockedListTotal es env st)

private theorem evalMatchResultExists {σ : Type} (env : SemEnv Value)
    (st : State σ) (v : Value) (pes : List (Pat × AstHOL.Exp)) (err_v : Value) :
    ∃ r : State σ × Result Value Value,
      BigStepEvaluateMatch true env st v pes err_v r := by
  induction pes generalizing st with
  | nil =>
      exact ⟨(st, .err (.raise err_v)),
        BigStepEvaluateMatch.nil true env v err_v st⟩
  | cons head rest ih =>
      rcases head with ⟨p, e⟩
      by_cases hdist : (patBindings p).Nodup
      · cases hm : pmatch env.c st.refs p v [] with
        | typeError =>
            exact ⟨(st, .err (.abort .typeError)),
              BigStepEvaluateMatch.consTypeError true env v p e rest st err_v hm⟩
        | noMatch =>
            obtain ⟨r, hr⟩ := ih st
            exact ⟨r, BigStepEvaluateMatch.consNoMatch true env v p e rest
              r st err_v hdist hm hr⟩
        | «match» env' =>
            obtain ⟨s1, r1, he⟩ := bigClockedTotal st
              { env with v := nsAppend (alistToNs env') env.v } e
            exact ⟨(s1, r1), BigStepEvaluateMatch.consMatch true env env' v p
              rest e (s1, r1) err_v st hdist hm he⟩
      · exact ⟨(st, .err (.abort .typeError)),
          BigStepEvaluateMatch.consBadBindings true env v p e rest st err_v
            hdist⟩

/-- HOL `run_eval_match` (introduced by `run_eval_spec`). -/
noncomputable def runEvalMatch {σ : Type} (env : SemEnv Value)
    (v : Value) (pes : List (Pat × AstHOL.Exp)) (err_v : Value) (st : State σ) :
    State σ × Result Value Value :=
  Classical.choose (evalMatchResultExists env st v pes err_v)

private theorem runEvalMatch_spec_single {σ : Type} (env : SemEnv Value)
    (v : Value) (pes : List (Pat × AstHOL.Exp)) (err_v : Value) (st : State σ) :
    BigStepEvaluateMatch true env st v pes err_v
      (runEvalMatch env v pes err_v st) :=
  Classical.choose_spec (evalMatchResultExists env st v pes err_v)

mutual
/-- HOL `run_eval_dec` clauses of `run_eval_dec_def` (`interpScript.sml:413-458`),
    in the source clause order. -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "run_eval_dec_def" 413]
noncomputable def runEvalDec {σ : Type} (env : SemEnv Value) (st : State σ) :
    Dec → State σ × Result (SemEnv Value) Value
  | .dlet _locs p e =>
      if (patBindings p).Nodup ∧ everyExp (oneConCheck env.c) e = true then
        match runEval env e st with
        | (st', .val v) =>
            match pmatch env.c st'.refs p v [] with
            | .typeError => (st', .err (.abort .typeError))
            | .noMatch => (st', .err (.raise bindExnV))
            | .match env' =>
                (st', .val { v := alistToNs env', c := nsEmpty })
        | (st', .err err) => (st', .err err)
      else (st, .err (.abort .typeError))
  | .dletrec _locs funs =>
      if (funs.map Prod.fst).Nodup ∧
          funs.all (fun (_, _, e) =>
            everyExp (oneConCheck env.c) e) = true then
        (st, .val { v := buildRecEnv funs env nsEmpty, c := nsEmpty })
      else (st, .err (.abort .typeError))
  | .dtype _locs tds =>
      if tds.all checkDupCtors = true then
        ({ st with nextTypeStamp := st.nextTypeStamp + tds.length },
          .val { v := nsEmpty, c := buildTdefs st.nextTypeStamp tds })
      else (st, .err (.abort .typeError))
  | .denv n =>
      match declareEnv st.evalState env with
      | none => (st, .err (.abort .typeError))
      | some (x, es') =>
          ({ st with evalState := es' },
            .val { v := nsSing n x, c := nsEmpty })
  | .dtabbrev _locs _tvs _tn _t =>
      (st, .val { v := nsEmpty, c := nsEmpty })
  | .dexn _locs cn ts =>
      ({ st with nextExnStamp := st.nextExnStamp + 1 },
        .val { v := nsEmpty,
               c := nsSing cn (ts.length, .exnStamp st.nextExnStamp) })
  | .dmod mn ds =>
      match runEvalDecs env st ds with
      | (st', .val env') =>
          (st', .val { v := nsLift mn env'.v, c := nsLift mn env'.c })
      | (st', .err err) => (st', .err err)
  | .dlocal lds ds =>
      match runEvalDecs env st lds with
      | (st', .val env') => runEvalDecs (extendDecEnv env' env) st' ds
      | (st', .err err) => (st', .err err)
termination_by d => sizeOf d

/-- HOL `run_eval_decs` clauses of `run_eval_dec_def`
    (`interpScript.sml:459-466`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "run_eval_dec_def" 413]
noncomputable def runEvalDecs {σ : Type} (env : SemEnv Value) (st : State σ) :
    List Dec → State σ × Result (SemEnv Value) Value
  | [] => (st, .val { v := nsEmpty, c := nsEmpty })
  | d :: ds =>
      match runEvalDec env st d with
      | (st', .val env') =>
          match runEvalDecs (extendDecEnv env' env) st' ds with
          | (st'', r) => (st'', combineDecResult env' r)
      | (st', .err err) => (st', .err err)
termination_by ds => sizeOf ds
end

/-- HOL `run_eval_spec_lem` (`interpScript.sml:15-48`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "run_eval_spec_lem" 15]
theorem runEvalSpecLem {σ : Type} :
    ∃ (run_eval : SemEnv Value → AstHOL.Exp → State σ →
        State σ × Result Value Value)
      (run_eval_list : SemEnv Value → List AstHOL.Exp → State σ →
        State σ × Result (List Value) Value)
      (run_eval_match : SemEnv Value → Value → List (Pat × AstHOL.Exp) → Value →
        State σ → State σ × Result Value Value),
      (∀ (env : SemEnv Value) (e : AstHOL.Exp) (st : State σ),
        BigStepEvaluate true env st e (run_eval env e st)) ∧
      (∀ (env : SemEnv Value) (es : List AstHOL.Exp) (st : State σ),
        BigStepEvaluateList true env st es (run_eval_list env es st)) ∧
      ∀ (env : SemEnv Value) (v : Value) (pes : List (Pat × AstHOL.Exp))
        (err_v : Value) (st : State σ),
        BigStepEvaluateMatch true env st v pes err_v
          (run_eval_match env v pes err_v st) :=
  ⟨runEval, runEvalList, runEvalMatch,
    runEval_spec_single, runEvalList_spec_single, runEvalMatch_spec_single⟩

/-- HOL `run_eval_spec` (`interpScript.sml:49-52`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "run_eval_spec" 49]
theorem runEvalSpec {σ : Type} :
    (∀ (env : SemEnv Value) (e : AstHOL.Exp) (st : State σ),
      BigStepEvaluate true env st e (runEval env e st)) ∧
    (∀ (env : SemEnv Value) (es : List AstHOL.Exp) (st : State σ),
      BigStepEvaluateList true env st es (runEvalList env es st)) ∧
    ∀ (env : SemEnv Value) (v : Value) (pes : List (Pat × AstHOL.Exp))
      (err_v : Value) (st : State σ),
      BigStepEvaluateMatch true env st v pes err_v
        (runEvalMatch env v pes err_v st) :=
  ⟨runEval_spec_single, runEvalList_spec_single,
    runEvalMatch_spec_single⟩

/-- HOL `evaluate_run_eval` (`interpScript.sml:53-60`). HOL's proof is 1
    line; this port is about 10x that with the private `runEval_spec_single`
    and `evalResultExists` helpers counted (7 own lines and 3 helper lines),
    because the biconditional is proved from the chosen-witness specification
    and determinism in two explicit directions. -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "evaluate_run_eval" 53]
theorem evaluateRunEval {σ : Type} (env : SemEnv Value) (e : AstHOL.Exp)
    (r : State σ × Result Value Value) (st : State σ) :
    BigStepEvaluate true env st e r ↔ runEval env e st = r := by
  constructor
  · intro h
    exact bigExpDeterm.1 true env st e (runEval env e st)
      (runEval_spec_single env e st) r h
  · intro h
    subst h
    exact runEval_spec_single env e st

/-- HOL `evaluate_run_eval_list` (`interpScript.sml:62-69`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "evaluate_run_eval_list" 62]
theorem evaluateRunEvalList {σ : Type} (env : SemEnv Value)
    (es : List AstHOL.Exp) (r : State σ × Result (List Value) Value)
    (st : State σ) :
    BigStepEvaluateList true env st es r ↔ runEvalList env es st = r := by
  constructor
  · intro h
    exact bigExpDeterm.2.1 true env st es (runEvalList env es st)
      (runEvalList_spec_single env es st) r h
  · intro h
    subst h
    exact runEvalList_spec_single env es st

/-- HOL `evaluate_run_eval_match` (`interpScript.sml:71-79`). HOL's proof is
    1 line; this port is about 32x that with the private
    `runEvalMatch_spec_single` and `evalMatchResultExists` helpers counted
    (8 own lines and 24 helper lines), because the match-list witness is
    constructed by induction over the patterns and the biconditional is then
    proved in two explicit directions. -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "evaluate_run_eval_match" 71]
theorem evaluateRunEvalMatch {σ : Type} (env : SemEnv Value)
    (v : Value) (pes : List (Pat × AstHOL.Exp))
    (r : State σ × Result Value Value) (err_v : Value) (st : State σ) :
    BigStepEvaluateMatch true env st v pes err_v r ↔
      runEvalMatch env v pes err_v st = r := by
  constructor
  · intro h
    exact bigExpDeterm.2.2 true env st v pes err_v
      (runEvalMatch env v pes err_v st)
      (runEvalMatch_spec_single env v pes err_v st) r h
  · intro h
    subst h
    exact runEvalMatch_spec_single env v pes err_v st

private theorem runEval_eq_of_eval {σ : Type} {env : SemEnv Value}
    {st : State σ} {e : AstHOL.Exp} {r : State σ × Result Value Value}
    (h : BigStepEvaluate true env st e r) : runEval env e st = r :=
  (evaluateRunEval env e r st).mp h

private theorem runEvalList_eq_of_eval {σ : Type} {env : SemEnv Value}
    {st : State σ} {es : List AstHOL.Exp}
    {r : State σ × Result (List Value) Value}
    (h : BigStepEvaluateList true env st es r) :
    runEvalList env es st = r :=
  (evaluateRunEvalList env es r st).mp h

private theorem runEvalMatch_eq_of_eval {σ : Type} {env : SemEnv Value}
    {st : State σ} {v err_v : Value} {pes : List (Pat × AstHOL.Exp)}
    {r : State σ × Result Value Value}
    (h : BigStepEvaluateMatch true env st v pes err_v r) :
    runEvalMatch env v pes err_v st = r :=
  (evaluateRunEvalMatch env v pes r err_v st).mp h

private theorem runEval_lit {σ : Type} (env : SemEnv Value) (l : Lit) :
    runEval (σ := σ) env (.lit l) = resultReturn (.litv l) := by
  funext st
  simp only [resultReturn]
  exact runEval_eq_of_eval (BigStepEvaluate.lit true env l st)

private theorem runEval_raise {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) :
    runEval (σ := σ) env (.raise e) =
      resultBind (runEval env e) (fun v1 => resultRaise (.raise v1)) := by
  funext st
  simp only [resultBind]
  cases h : runEval env e st with
  | mk st1 res =>
    cases res with
    | val v =>
        simp only [resultRaise]
        apply runEval_eq_of_eval
        exact BigStepEvaluate.raiseRval true env e st st1 v
          ((evaluateRunEval env e (st1, .val v) st).mpr h)
    | err err =>
        apply runEval_eq_of_eval
        exact BigStepEvaluate.raiseRerr true env e st st1 err
          ((evaluateRunEval env e (st1, .err err) st).mpr h)

private theorem runEval_handle {σ : Type} (env : SemEnv Value)
    (e1 : AstHOL.Exp) (pes : List (Pat × AstHOL.Exp)) :
    runEval (σ := σ) env (.handle e1 pes) =
      fun st => match runEval env e1 st with
      | (st', .val v) => (st', .val v)
      | (st', .err (.raise v)) =>
          if canPmatchAll env.c st'.refs (pes.map Prod.fst) v then
            runEvalMatch env v pes v st'
          else resultRaise (.abort .typeError) st'
      | (st', .err (.abort a)) => (st', .err (.abort a)) := by
  funext st
  simp only [resultRaise]
  cases h : runEval env e1 st with
  | mk st' res =>
    cases res with
    | val v =>
        apply runEval_eq_of_eval
        exact BigStepEvaluate.handleRval true env e1 pes st st' v
          ((evaluateRunEval env e1 (st', .val v) st).mpr h)
    | err err =>
        cases err with
        | raise v =>
            have hev := (evaluateRunEval env e1
              (st', .err (.raise v)) st).mpr h
            by_cases hcan :
                canPmatchAll env.c st'.refs (pes.map Prod.fst) v = true
            · simp only [hcan, ↓reduceIte]
              apply runEval_eq_of_eval
              exact BigStepEvaluate.handleMatch true env e1 pes v st st'
                (runEvalMatch env v pes v st') hev
                (runEvalMatch_spec_single env v pes v st') hcan
            · have hfalse : canPmatchAll env.c st'.refs
                  (pes.map Prod.fst) v = false := by
                cases hb : canPmatchAll env.c st'.refs
                    (pes.map Prod.fst) v
                all_goals simp_all
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
              apply runEval_eq_of_eval
              exact BigStepEvaluate.handleNoMatch true env e1 pes v st st'
                hev (by simpa using hcan)
        | abort a =>
            apply runEval_eq_of_eval
            exact BigStepEvaluate.handleAbort true env e1 pes st st' a
              ((evaluateRunEval env e1 (st', .err (.abort a)) st).mpr h)

private theorem runEval_con {σ : Type} (env : SemEnv Value)
    (cn : Option (Ident ModN ConN)) (es : List AstHOL.Exp) :
    runEval (σ := σ) env (.con cn es) =
      match cn with
      | none =>
          resultBind (runEvalList env es.reverse)
            (fun vs => resultReturn (.conv none vs.reverse))
      | some n =>
          match nsLookup env.c n with
          | none => resultRaise (.abort .typeError)
          | some (l, t) =>
              if l = es.length then
                resultBind (runEvalList env es.reverse)
                  (fun vs => resultReturn (.conv (some t) vs.reverse))
              else resultRaise (.abort .typeError) := by
  funext st
  cases cn with
  | none =>
      simp only [resultBind, resultReturn]
      cases h : runEvalList env es.reverse st with
      | mk st' res =>
        cases res with
        | val vs =>
            apply runEval_eq_of_eval
            have hlist : BigStepEvaluateList true env st es.reverse
                (st', .val vs) :=
              (evaluateRunEvalList env es.reverse (st', .val vs) st).mpr h
            exact BigStepEvaluate.conNone true env none es vs st st'
              (.conv none vs.reverse) rfl rfl hlist
        | err err =>
            apply runEval_eq_of_eval
            have hlist : BigStepEvaluateList true env st es.reverse
                (st', .err err) :=
              (evaluateRunEvalList env es.reverse (st', .err err) st).mpr h
            exact BigStepEvaluate.conErr true env none es err st st' rfl hlist
  | some n =>
      cases hl : nsLookup env.c n with
      | none =>
          simp only [hl, resultRaise]
          apply runEval_eq_of_eval
          exact BigStepEvaluate.conBadCheck true env (some n) es st
            (by simp [doConCheck, hl])
      | some entry =>
          rcases entry with ⟨l, t⟩
          simp only [hl]
          by_cases hlen : l = es.length
          · rw [ite_eq_left hlen]
            simp only [resultBind]
            cases h : runEvalList env es.reverse st with
            | mk st' res =>
              cases res with
              | val vs =>
                  simp only [resultReturn]
                  apply runEval_eq_of_eval
                  have hlist : BigStepEvaluateList true env st es.reverse
                      (st', .val vs) :=
                    (evaluateRunEvalList env es.reverse
                      (st', .val vs) st).mpr h
                  exact BigStepEvaluate.conNone true env (some n) es vs
                    st st' (.conv (some t) vs.reverse)
                    (by simp [doConCheck, hl, hlen])
                    (by simp [buildConv, hl]) hlist
              | err err =>
                  apply runEval_eq_of_eval
                  have hlist : BigStepEvaluateList true env st es.reverse
                      (st', .err err) :=
                    (evaluateRunEvalList env es.reverse
                      (st', .err err) st).mpr h
                  exact BigStepEvaluate.conErr true env (some n) es err
                    st st' (by simp [doConCheck, hl, hlen]) hlist
          · rw [ite_eq_right hlen, resultRaise]
            apply runEval_eq_of_eval
            exact BigStepEvaluate.conBadCheck true env (some n) es st
              (by
                simp [doConCheck, hl]
                omega)

private theorem runEval_var {σ : Type} (env : SemEnv Value)
    (n : Ident ModN VarN) :
    runEval (σ := σ) env (.var n) =
      match nsLookup env.v n with
      | none => resultRaise (.abort .typeError)
      | some v => resultReturn v := by
  funext st
  cases hl : nsLookup env.v n with
  | none =>
      simp only [resultRaise]
      apply runEval_eq_of_eval
      exact BigStepEvaluate.varNone true env n st hl
  | some v =>
      simp only [resultReturn]
      apply runEval_eq_of_eval
      exact BigStepEvaluate.varSome true env n v st hl

private theorem runEval_fn {σ : Type} (env : SemEnv Value)
    (n : VarN) (e : AstHOL.Exp) :
    runEval (σ := σ) env (.fn n e) = resultReturn (.closure env n e) := by
  funext st
  simp only [resultReturn]
  exact runEval_eq_of_eval (BigStepEvaluate.fn true env n e st)

private theorem runEval_log {σ : Type} (env : SemEnv Value)
    (lop : Lop) (e1 e2 : AstHOL.Exp) :
    runEval (σ := σ) env (.log lop e1 e2) =
      resultBind (runEval env e1) (fun v1 =>
        match doLog lop v1 e2 with
        | none => resultRaise (.abort .typeError)
        | some (.val v) => resultReturn v
        | some (.exp e') => runEval env e') := by
  funext st
  simp only [resultBind]
  cases h : runEval env e1 st with
  | mk st1 res =>
    cases res with
    | val v =>
        cases hl : doLog lop v e2 with
        | none =>
            simp only [hl, resultRaise]
            apply runEval_eq_of_eval
            exact BigStepEvaluate.logNone true env lop e1 e2 v st st1
              ((evaluateRunEval env e1 (st1, .val v) st).mpr h) hl
        | some ov =>
            cases ov with
            | val v' =>
                simp only [hl, resultReturn]
                apply runEval_eq_of_eval
                exact BigStepEvaluate.logVal true env lop e1 e2 v v' st st1
                  ((evaluateRunEval env e1 (st1, .val v) st).mpr h) hl
            | exp e' =>
                simp only [hl]
                apply runEval_eq_of_eval
                exact BigStepEvaluate.logExp true env lop e1 e2 v e'
                  (runEval env e' st1) st st1
                  ((evaluateRunEval env e1 (st1, .val v) st).mpr h) hl
                  (runEval_spec_single env e' st1)
    | err err =>
        apply runEval_eq_of_eval
        exact BigStepEvaluate.logErr true env lop e1 e2 err st st1
          ((evaluateRunEval env e1 (st1, .err err) st).mpr h)

private theorem runEval_if {σ : Type} (env : SemEnv Value)
    (e1 e2 e3 : AstHOL.Exp) :
    runEval (σ := σ) env (.if_ e1 e2 e3) =
      resultBind (runEval env e1) (fun v1 =>
        match doIf v1 e2 e3 with
        | none => resultRaise (.abort .typeError)
        | some e' => runEval env e') := by
  funext st
  simp only [resultBind]
  cases h : runEval env e1 st with
  | mk st1 res =>
    cases res with
    | val v =>
        cases hi : doIf v e2 e3 with
        | none =>
            simp only [hi, resultRaise]
            apply runEval_eq_of_eval
            exact BigStepEvaluate.ifNone true env e1 e2 e3 v st st1
              ((evaluateRunEval env e1 (st1, .val v) st).mpr h) hi
        | some e' =>
            simp only [hi]
            apply runEval_eq_of_eval
            exact BigStepEvaluate.ifExp true env e1 e2 e3 v e'
              (runEval env e' st1) st st1
              ((evaluateRunEval env e1 (st1, .val v) st).mpr h) hi
              (runEval_spec_single env e' st1)
    | err err =>
        apply runEval_eq_of_eval
        exact BigStepEvaluate.ifErr true env e1 e2 e3 err st st1
          ((evaluateRunEval env e1 (st1, .err err) st).mpr h)

private theorem runEval_mat {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (pes : List (Pat × AstHOL.Exp)) :
    runEval (σ := σ) env (.mat e pes) =
      resultBind (runEval env e) (fun v =>
        resultBind getStore (fun st =>
          if canPmatchAll env.c st.refs (pes.map Prod.fst) v then
            runEvalMatch env v pes bindExnV
          else resultRaise (.abort .typeError))) := by
  funext st
  simp only [resultBind, getStore]
  cases h : runEval env e st with
  | mk st1 res =>
    cases res with
    | val v =>
        by_cases hcan :
            canPmatchAll env.c st1.refs (pes.map Prod.fst) v = true
        · simp only [hcan, ↓reduceIte]
          apply runEval_eq_of_eval
          exact BigStepEvaluate.matMatch true env e pes v
            (runEvalMatch env v pes bindExnV st1) st st1
            ((evaluateRunEval env e (st1, .val v) st).mpr h)
            (runEvalMatch_spec_single env v pes bindExnV st1) hcan
        · have hfalse : canPmatchAll env.c st1.refs
              (pes.map Prod.fst) v = false := by
            cases hb : canPmatchAll env.c st1.refs
                (pes.map Prod.fst) v
            all_goals simp_all
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          apply runEval_eq_of_eval
          exact BigStepEvaluate.matNoMatch true env e pes v st st1
            ((evaluateRunEval env e (st1, .val v) st).mpr h)
            (by simpa using hcan)
    | err err =>
        apply runEval_eq_of_eval
        exact BigStepEvaluate.matErr true env e pes err st st1
          ((evaluateRunEval env e (st1, .err err) st).mpr h)

private theorem runEval_let {σ : Type} (env : SemEnv Value)
    (x : Option VarN) (e1 e2 : AstHOL.Exp) :
    runEval (σ := σ) env (.let_ x e1 e2) =
      resultBind (runEval env e1) (fun v1 =>
        runEval ({ env with v := nsOptBind x v1 env.v }) e2) := by
  funext st
  simp only [resultBind]
  cases h : runEval env e1 st with
  | mk st1 res =>
    cases res with
    | val v =>
        apply runEval_eq_of_eval
        exact BigStepEvaluate.letExp true env x e1 e2 v
          (runEval ({ env with v := nsOptBind x v env.v }) e2 st1) st st1
          ((evaluateRunEval env e1 (st1, .val v) st).mpr h)
          (runEval_spec_single { env with v := nsOptBind x v env.v } e2 st1)
    | err err =>
        apply runEval_eq_of_eval
        exact BigStepEvaluate.letErr true env x e1 e2 err st st1
          ((evaluateRunEval env e1 (st1, .err err) st).mpr h)

private theorem runEval_letrec {σ : Type} (env : SemEnv Value)
    (funs : List (VarN × VarN × AstHOL.Exp)) (e : AstHOL.Exp) :
    runEval (σ := σ) env (.letrec funs e) =
      if (funs.map Prod.fst).Nodup then
        runEval ({ env with v := buildRecEnv funs env env.v }) e
      else resultRaise (.abort .typeError) := by
  funext st
  by_cases hdist : (funs.map Prod.fst).Nodup
  · rw [ite_eq_left hdist]
    apply runEval_eq_of_eval
    exact BigStepEvaluate.letrecOk true env funs e
      (runEval ({ env with v := buildRecEnv funs env env.v }) e st) st
      hdist (runEval_spec_single { env with v := buildRecEnv funs env env.v } e st)
  · rw [ite_eq_right hdist, resultRaise]
    apply runEval_eq_of_eval
    exact BigStepEvaluate.letrecBad true env funs e st hdist

private theorem runEval_tannot {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (t : AstT) :
    runEval (σ := σ) env (.tannot e t) = runEval env e := by
  funext st
  apply runEval_eq_of_eval
  exact BigStepEvaluate.tannot true env e t st (runEval env e st)
    (runEval_spec_single env e st)

private theorem runEval_lannot {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (l : Locs) :
    runEval (σ := σ) env (.lannot e l) = runEval env e := by
  funext st
  apply runEval_eq_of_eval
  exact BigStepEvaluate.lannot true env e l st (runEval env e st)
    (runEval_spec_single env e st)

private theorem runEvalList_nil {σ : Type} (env : SemEnv Value) :
    runEvalList (σ := σ) env [] = resultReturn [] := by
  funext st
  simp only [resultReturn]
  exact runEvalList_eq_of_eval (BigStepEvaluateList.nil true env st)

private theorem runEvalList_cons {σ : Type} (env : SemEnv Value)
    (e : AstHOL.Exp) (es : List AstHOL.Exp) :
    runEvalList (σ := σ) env (e :: es) =
      resultBind (runEval env e) (fun v =>
        resultBind (runEvalList env es) (fun vs => resultReturn (v :: vs))) := by
  funext st
  simp only [resultBind]
  cases h : runEval env e st with
  | mk st1 res =>
    cases res with
    | val v =>
        cases ht : runEvalList env es st1 with
        | mk st2 res2 =>
          cases res2 with
          | val vs =>
              dsimp only
              rw [ht]
              dsimp only
              simp only [resultReturn]
              apply runEvalList_eq_of_eval
              exact BigStepEvaluateList.consVal true env e es v vs st st1 st2
                ((evaluateRunEval env e (st1, .val v) st).mpr h)
                ((evaluateRunEvalList env es (st2, .val vs) st1).mpr ht)
          | err err =>
              dsimp only
              rw [ht]
              dsimp only
              apply runEvalList_eq_of_eval
              exact BigStepEvaluateList.consTailErr true env e es v err
                st st1 st2
                ((evaluateRunEval env e (st1, .val v) st).mpr h)
                ((evaluateRunEvalList env es (st2, .err err) st1).mpr ht)
    | err err =>
        apply runEvalList_eq_of_eval
        exact BigStepEvaluateList.consErr true env e es err st st1
          ((evaluateRunEval env e (st1, .err err) st).mpr h)

private theorem resultBind_getStore {σ α : Type}
    (f : State σ → State σ → State σ × Result α Value) (s : State σ) :
    resultBind getStore f s = f s s := by
  simp [resultBind, getStore]

private theorem resultBind_setStore {σ α : Type} (s : State σ)
    (f : Unit → State σ → State σ × Result α Value) (s0 : State σ) :
    resultBind (setStore s) f s0 = f () s := by
  simp [resultBind, setStore]

private theorem resultBind_decClock {σ α : Type}
    (f : Unit → State σ → State σ × Result α Value) (s0 : State σ) :
    resultBind decClock f s0 =
      if s0.clock = 0 then (s0, .err (.abort .timeoutError))
      else f () { s0 with clock := s0.clock - 1 } := by
  by_cases h : s0.clock = 0
  · simp [resultBind, decClock, h]
  · simp [resultBind, decClock, h]

private theorem op_eq_eval_of_getOpClass_evalOp {op : Op}
    (h : getOpClass op = .evalOp) : op = .eval := by
  cases op with
  | eval => rfl
  | thunkOp t =>
      by_cases ht : t = .forceThunk
      all_goals simp [getOpClass, ht] at h
  | _ => simp [getOpClass] at h

private theorem doApp_eval_none {σ : Type}
    (state : Store Value × HolFfiState σ) (vs : List Value) :
    doApp state .eval vs = none := by
  simp [doApp, doAppNumericCore, doAppBasic]

private theorem runEval_app {σ : Type} (env : SemEnv Value)
    (op : Op) (es : List AstHOL.Exp) :
    runEval (σ := σ) env (.app op es) =
      resultBind (runEvalList env es.reverse) (fun vs =>
        resultBind getStore (fun st =>
          match getOpClass op with
          | .evalOp => resultRaise (.abort .typeError)
          | .funApp =>
              match doOpApp vs.reverse with
              | none => resultRaise (.abort .typeError)
              | some (env', e3) =>
                  resultBind decClock (fun () => runEval env' e3)
          | .force =>
              match destThunk vs.reverse st.refs with
              | .badRef => resultRaise (.abort .typeError)
              | .notThunk => resultRaise (.abort .typeError)
              | .isThunk .evaluated v => resultReturn v
              | .isThunk .notEvaluated f =>
                  match doOpApp [f, .conv none []] with
                  | none => resultRaise (.abort .typeError)
                  | some (env', e) =>
                      resultBind decClock (fun () =>
                        resultBind (runEval env' e) (fun v2 =>
                          resultBind getStore (fun st =>
                            match updateThunk vs.reverse st.refs [v2] with
                            | none => resultRaise (.abort .typeError)
                            | some refs =>
                                resultBind (setStore { st with refs := refs })
                                  (fun () => resultReturn v2))))
          | .simple =>
              match doApp (st.refs, st.ffi) op vs.reverse with
              | none => resultRaise (.abort .typeError)
              | some ((refs', ffi'), res) =>
                  resultBind (setStore { st with refs := refs', ffi := ffi' })
                    (fun () s => (s, res)))) := by
  funext st
  simp only [resultBind]
  cases hl : runEvalList env es.reverse st with
  | mk st1 lres =>
    cases lres with
    | err err =>
        dsimp only
        apply runEval_eq_of_eval
        exact BigStepEvaluate.appErr true env op es err st st1
          ((evaluateRunEvalList env es.reverse (st1, .err err) st).mpr hl)
    | val vs =>
        dsimp only
        simp only [getStore]
        cases hc : getOpClass op with
        | evalOp =>
            dsimp only
            simp only [resultRaise]
            apply runEval_eq_of_eval
            have hop := op_eq_eval_of_getOpClass_evalOp hc
            subst hop
            have hlist := (evaluateRunEvalList env es.reverse
              (st1, .val vs) st).mpr hl
            have hnf : ¬ BigStepOpClass .eval .funApp :=
              fun h => by
                have hiff := (getOpClassOpClass .eval).1
                rw [show getOpClass .eval = .evalOp by rfl] at hiff
                have := hiff.mpr h
                cases this
            have hnf2 : ¬ BigStepOpClass .eval .force :=
              fun h => by
                have hiff := (getOpClassOpClass .eval).2.2
                have := hiff.mpr h
                cases this
            exact BigStepEvaluate.appBad true env .eval es vs st st1 hlist
              (doApp_eval_none (st1.refs, st1.ffi) vs.reverse) hnf hnf2
        | funApp =>
            dsimp only
            have hclass := (getOpClassOpClass op).1.mp hc
            have hlist := (evaluateRunEvalList env es.reverse
              (st1, .val vs) st).mpr hl
            cases happ : doOpApp vs.reverse with
            | none =>
                simp only [resultRaise]
                apply runEval_eq_of_eval
                exact BigStepEvaluate.appFunAppNone op true env es vs st st1
                  hlist happ hclass
            | some pair =>
                rcases pair with ⟨env', e3⟩
                dsimp only
                by_cases hzero : st1.clock = 0
                · rw [resultBind_decClock, ite_eq_left hzero]
                  apply runEval_eq_of_eval
                  exact BigStepEvaluate.appFunAppTimeout op true env es vs
                    env' e3 st st1 hlist happ hzero hclass (by simp)
                · rw [resultBind_decClock, ite_eq_right hzero]
                  apply runEval_eq_of_eval
                  exact BigStepEvaluate.appFunApp op true env es vs env' e3
                    (runEval env' e3 { st1 with clock := st1.clock - 1 })
                    st st1 hlist happ (fun _ => hzero) hclass
                    (runEval_spec_single env' e3
                      { st1 with clock := st1.clock - 1 })
        | force =>
            dsimp only
            have hclass := (getOpClassOpClass op).2.2.mp hc
            have hlist := (evaluateRunEvalList env es.reverse
              (st1, .val vs) st).mpr hl
            cases hthunk : destThunk vs.reverse st1.refs with
            | badRef =>
                simp only [resultRaise]
                apply runEval_eq_of_eval
                exact BigStepEvaluate.appForceBadRef true env op es vs
                  st st1 hlist hclass hthunk
            | notThunk =>
                simp only [resultRaise]
                apply runEval_eq_of_eval
                exact BigStepEvaluate.appForceNotThunk true env op es vs
                  st st1 hlist hclass hthunk
            | isThunk mode val =>
                cases mode with
                | evaluated =>
                    simp only [resultReturn]
                    apply runEval_eq_of_eval
                    exact BigStepEvaluate.appForceEvaluated true env op es vs
                      val st st1 hlist hclass hthunk
                | notEvaluated =>
                    dsimp only
                    cases happ : doOpApp [val, .conv none []] with
                    | none =>
                        simp only [resultRaise]
                        apply runEval_eq_of_eval
                        exact BigStepEvaluate.appForceNoApp true env op es vs
                          st st1 val hlist hclass hthunk happ
                    | some pair =>
                        rcases pair with ⟨env', e⟩
                        dsimp only
                        by_cases hzero : st1.clock = 0
                        · rw [resultBind_decClock, ite_eq_left hzero]
                          apply runEval_eq_of_eval
                          exact BigStepEvaluate.appForceTimeout true env op es
                            vs st st1 val (env', e) hlist hclass hthunk happ
                            (by simp) hzero
                        · rw [resultBind_decClock, ite_eq_right hzero]
                          rw [resultBind]
                          cases hr : runEval env' e
                              { st1 with clock := st1.clock - 1 } with
                          | mk st2 res2 =>
                            cases res2 with
                            | err err =>
                                dsimp only
                                apply runEval_eq_of_eval
                                exact BigStepEvaluate.appForceErr true env op
                                  es vs st st1 val env' e st2 err hlist
                                  hclass hthunk happ (fun _ => hzero)
                                  ((evaluateRunEval env' e (st2, .err err)
                                    { st1 with clock := st1.clock - 1 }).mpr hr)
                            | val v2 =>
                                dsimp only
                                rw [resultBind_getStore]
                                cases hupd : updateThunk vs.reverse st2.refs
                                    [v2] with
                                | none =>
                                    simp only [resultRaise]
                                    apply runEval_eq_of_eval
                                    exact BigStepEvaluate.appForceUpdateNone
                                      true env op es vs st st1 val env' e st2
                                      v2 hlist hclass hthunk happ
                                      (fun _ => hzero)
                                      ((evaluateRunEval env' e (st2, .val v2)
                                        { st1 with clock := st1.clock - 1 }).mpr hr)
                                      hupd
                                | some refs =>
                                    dsimp only
                                    rw [resultBind_setStore]
                                    simp only [resultReturn]
                                    apply runEval_eq_of_eval
                                    exact BigStepEvaluate.appForceUpdateSome
                                      true env op es vs st st1 val env' e st2
                                      v2 refs hlist hclass hthunk happ
                                      (fun _ => hzero)
                                      ((evaluateRunEval env' e (st2, .val v2)
                                        { st1 with clock := st1.clock - 1 }).mpr hr)
                                      hupd
        | simple =>
            dsimp only
            have hclass := (getOpClassOpClass op).2.1.mp hc
            have hlist := (evaluateRunEvalList env es.reverse
              (st1, .val vs) st).mpr hl
            cases hdo : doApp (st1.refs, st1.ffi) op vs.reverse with
            | none =>
                simp only [resultRaise]
                apply runEval_eq_of_eval
                have hnf : ¬ BigStepOpClass op .funApp := by
                  intro h
                  have hg := (getOpClassOpClass op).1.mpr h
                  rw [hc] at hg
                  cases hg
                have hnf2 : ¬ BigStepOpClass op .force := by
                  intro h
                  have hg := (getOpClassOpClass op).2.2.mpr h
                  rw [hc] at hg
                  cases hg
                exact BigStepEvaluate.appBad true env op es vs st st1 hlist
                  hdo hnf hnf2
            | some result =>
                rcases result with ⟨⟨refs', ffi'⟩, res⟩
                dsimp only
                rw [resultBind_setStore]
                apply runEval_eq_of_eval
                exact BigStepEvaluate.appSimple true env op es vs res
                  st st1 refs' ffi' hlist hdo hclass

private theorem runEvalMatch_nil {σ : Type} (env : SemEnv Value)
    (v err_v : Value) :
    runEvalMatch (σ := σ) env v [] err_v =
      resultRaise (.raise err_v) := by
  funext st
  simp only [resultRaise]
  exact runEvalMatch_eq_of_eval
    (BigStepEvaluateMatch.nil true env v err_v st)

private theorem runEvalMatch_cons {σ : Type} (env : SemEnv Value)
    (v : Value) (p : Pat) (e : AstHOL.Exp)
    (pes : List (Pat × AstHOL.Exp)) (err_v : Value) :
    runEvalMatch (σ := σ) env v ((p, e) :: pes) err_v =
      resultBind getStore (fun st =>
        if (patBindings p).Nodup then
          match pmatch env.c st.refs p v [] with
          | .typeError => resultRaise (.abort .typeError)
          | .noMatch => runEvalMatch env v pes err_v
          | .match env' =>
              runEval ({ env with v := nsAppend (alistToNs env') env.v }) e
        else resultRaise (.abort .typeError)) := by
  funext st
  simp only [resultBind, getStore]
  by_cases hdist : (patBindings p).Nodup
  · simp only [hdist, ↓reduceIte]
    cases hm : pmatch env.c st.refs p v [] with
    | typeError =>
        simp only [resultRaise]
        apply runEvalMatch_eq_of_eval
        exact BigStepEvaluateMatch.consTypeError true env v p e pes st
          err_v hm
    | noMatch =>
        apply runEvalMatch_eq_of_eval
        exact BigStepEvaluateMatch.consNoMatch true env v p e pes
          (runEvalMatch env v pes err_v st) st err_v hdist hm
          (runEvalMatch_spec_single env v pes err_v st)
    | «match» env' =>
        apply runEvalMatch_eq_of_eval
        exact BigStepEvaluateMatch.consMatch true env env' v p pes e
          (runEval ({ env with v := nsAppend (alistToNs env') env.v }) e st)
          err_v st hdist hm
          (runEval_spec_single
            { env with v := nsAppend (alistToNs env') env.v } e st)
  · simp only [hdist, ↓reduceIte, resultRaise]
    apply runEvalMatch_eq_of_eval
    exact BigStepEvaluateMatch.consBadBindings true env v p e pes st
      err_v hdist

set_option linter.unusedVariables false in
/-- HOL `run_eval_def` (`interpScript.sml:147-412`): the eighteen functional
    big-step equations of `run_eval`, `run_eval_list` and `run_eval_match`.
    HOL quantifies the free `es` of the App clause outermost; Lean binds it
    inside that conjunct, which is equivalent because `es` occurs only there.
    Proof-length note: HOL's proof is 98 lines; this port is about 5.8x that
    with the private equation helpers and `evalMatchResultExists` counted
    (38 own lines and 534 helper lines), because each equation is discharged
    separately from the chosen result functions. -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "run_eval_def" 147]
theorem runEvalDef
    {σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ σ₇ σ₈ σ₉ σ₁₀ σ₁₁ σ₁₂ σ₁₃ σ₁₄ σ₁₅ σ₁₆ : Type} :
    (∀ (st : State σ₀) (env : SemEnv Value) (l : Lit),
      runEval (σ := σ₁) env (.lit l) = resultReturn (.litv l)) ∧
    (∀ (st : State σ₀) (env : SemEnv Value) (e : AstHOL.Exp),
      runEval (σ := σ₂) env (.raise e) =
        resultBind (runEval env e) (fun v1 => resultRaise (.raise v1))) ∧
    (∀ (env : SemEnv Value) (e1 : AstHOL.Exp)
        (pes : List (Pat × AstHOL.Exp)),
      runEval (σ := σ₀) env (.handle e1 pes) =
        fun st => match runEval env e1 st with
        | (st', .val v) => (st', .val v)
        | (st', .err (.raise v)) =>
            if canPmatchAll env.c st'.refs (pes.map Prod.fst) v then
              runEvalMatch env v pes v st'
            else resultRaise (.abort .typeError) st'
        | (st', .err (.abort a)) => (st', .err (.abort a))) ∧
    (∀ (env : SemEnv Value) (cn : Option (Ident ModN ConN))
        (es : List AstHOL.Exp),
      runEval (σ := σ₃) env (.con cn es) =
        match cn with
        | none =>
            resultBind (runEvalList env es.reverse)
              (fun vs => resultReturn (.conv none vs.reverse))
        | some n =>
            match nsLookup env.c n with
            | none => resultRaise (.abort .typeError)
            | some (l, t) =>
                if l = es.length then
                  resultBind (runEvalList env es.reverse)
                    (fun vs => resultReturn (.conv (some t) vs.reverse))
                else resultRaise (.abort .typeError)) ∧
    (∀ (env : SemEnv Value) (n : Ident ModN VarN),
      runEval (σ := σ₄) env (.var n) =
        match nsLookup env.v n with
        | none => resultRaise (.abort .typeError)
        | some v => resultReturn v) ∧
    (∀ (env : SemEnv Value) (n : VarN) (e : AstHOL.Exp),
      runEval (σ := σ₅) env (.fn n e) =
        resultReturn (.closure env n e)) ∧
    (∀ (env : SemEnv Value) (op : Op)
        (e1 : σ₆) (e2 : σ₇) (es : List AstHOL.Exp),
      runEval (σ := σ₀) env (.app op es) =
        resultBind (runEvalList env es.reverse) (fun vs =>
          resultBind getStore (fun st =>
            match getOpClass op with
            | .evalOp => resultRaise (.abort .typeError)
            | .funApp =>
                match doOpApp vs.reverse with
                | none => resultRaise (.abort .typeError)
                | some (env', e3) =>
                    resultBind decClock (fun () => runEval env' e3)
            | .force =>
                match destThunk vs.reverse st.refs with
                | .badRef => resultRaise (.abort .typeError)
                | .notThunk => resultRaise (.abort .typeError)
                | .isThunk .evaluated v => resultReturn v
                | .isThunk .notEvaluated f =>
                    match doOpApp [f, .conv none []] with
                    | none => resultRaise (.abort .typeError)
                    | some (env', e) =>
                        resultBind decClock (fun () =>
                          resultBind (runEval env' e) (fun v2 =>
                            resultBind getStore (fun st =>
                              match updateThunk vs.reverse st.refs [v2] with
                              | none => resultRaise (.abort .typeError)
                              | some refs =>
                                  resultBind (setStore { st with refs := refs })
                                    (fun () => resultReturn v2))))
            | .simple =>
                match doApp (st.refs, st.ffi) op vs.reverse with
                | none => resultRaise (.abort .typeError)
                | some ((refs', ffi'), res) =>
                    resultBind (setStore { st with refs := refs', ffi := ffi' })
                      (fun () s => (s, res))))) ∧
    (∀ (env : SemEnv Value) (lop : Lop) (e1 e2 : AstHOL.Exp),
      runEval (σ := σ₈) env (.log lop e1 e2) =
        resultBind (runEval env e1) (fun v1 =>
          match doLog lop v1 e2 with
          | none => resultRaise (.abort .typeError)
          | some (.val v) => resultReturn v
          | some (.exp e') => runEval env e')) ∧
    (∀ (env : SemEnv Value) (e1 e2 e3 : AstHOL.Exp),
      runEval (σ := σ₉) env (.if_ e1 e2 e3) =
        resultBind (runEval env e1) (fun v1 =>
          match doIf v1 e2 e3 with
          | none => resultRaise (.abort .typeError)
          | some e' => runEval env e')) ∧
    (∀ (env : SemEnv Value) (e : AstHOL.Exp)
        (pes : List (Pat × AstHOL.Exp)),
      runEval (σ := σ₀) env (.mat e pes) =
        resultBind (runEval env e) (fun v =>
          resultBind getStore (fun st =>
            if canPmatchAll env.c st.refs (pes.map Prod.fst) v then
              runEvalMatch env v pes bindExnV
            else resultRaise (.abort .typeError)))) ∧
    (∀ (env : SemEnv Value) (x : Option VarN) (e1 e2 : AstHOL.Exp),
      runEval (σ := σ₁₀) env (.let_ x e1 e2) =
        resultBind (runEval env e1) (fun v1 =>
          runEval ({ env with v := nsOptBind x v1 env.v }) e2)) ∧
    (∀ (env : SemEnv Value) (funs : List (VarN × VarN × AstHOL.Exp))
        (e : AstHOL.Exp),
      runEval (σ := σ₁₁) env (.letrec funs e) =
        if (funs.map Prod.fst).Nodup then
          runEval ({ env with v := buildRecEnv funs env env.v }) e
        else resultRaise (.abort .typeError)) ∧
    (∀ (env : SemEnv Value) (t : AstT) (e : AstHOL.Exp),
      runEval (σ := σ₁₂) env (.tannot e t) = runEval env e) ∧
    (∀ (env : SemEnv Value) (l : Locs) (e : AstHOL.Exp),
      runEval (σ := σ₁₃) env (.lannot e l) = runEval env e) ∧
    (∀ (env : SemEnv Value),
      runEvalList (σ := σ₁₄) env [] = resultReturn []) ∧
    (∀ (env : SemEnv Value) (e : AstHOL.Exp) (es : List AstHOL.Exp),
      runEvalList (σ := σ₁₅) env (e :: es) =
        resultBind (runEval env e) (fun v =>
          resultBind (runEvalList env es)
            (fun vs => resultReturn (v :: vs)))) ∧
    (∀ (env : SemEnv Value) (v err_v : Value),
      runEvalMatch (σ := σ₁₆) env v [] err_v =
        resultRaise (.raise err_v)) ∧
    ∀ (env : SemEnv Value) (v : Value) (p : Pat) (e : AstHOL.Exp)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value),
      runEvalMatch (σ := σ₀) env v ((p, e) :: pes) err_v =
        resultBind getStore (fun st =>
          if (patBindings p).Nodup then
            match pmatch env.c st.refs p v [] with
            | .typeError => resultRaise (.abort .typeError)
            | .noMatch => runEvalMatch env v pes err_v
            | .match env' =>
                runEval ({ env with v := nsAppend (alistToNs env') env.v }) e
          else resultRaise (.abort .typeError)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro _ env l
    exact runEval_lit env l
  · intro _ env e
    exact runEval_raise env e
  · intro env e1 pes
    exact runEval_handle env e1 pes
  · intro env cn es
    exact runEval_con env cn es
  · intro env n
    exact runEval_var env n
  · intro env n e
    exact runEval_fn env n e
  · intro env op _ _ es
    exact runEval_app env op es
  · intro env lop e1 e2
    exact runEval_log env lop e1 e2
  · intro env e1 e2 e3
    exact runEval_if env e1 e2 e3
  · intro env e pes
    exact runEval_mat env e pes
  · intro env x e1 e2
    exact runEval_let env x e1 e2
  · intro env funs e
    exact runEval_letrec env funs e
  · intro env t e
    exact runEval_tannot env e t
  · intro env l e
    exact runEval_lannot env e l
  · intro env
    exact runEvalList_nil env
  · intro env e es
    exact runEvalList_cons env e es
  · intro env v err_v
    exact runEvalMatch_nil env v err_v
  · intro env v p e pes err_v
    exact runEvalMatch_cons env v p e pes err_v

/-- HOL `run_eval_decs_spec` (`interpScript.sml:469-485`).
    Proof-length note: HOL's proof is 8 lines; this port is about 21.2x that
    (170 own lines), because Lean spells out the ten mutual structural clauses
    and their if/match/error cases explicitly instead of using HOL's
    `every_case_tac` and `metis_tac` after the mutual induction. -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "run_eval_decs_spec" 469]
theorem runEvalDecsSpec {σ : Type} :
    (∀ (d : Dec) (st : State σ) (env : SemEnv Value) (st' : State σ)
        (r : Result (SemEnv Value) Value),
      runEvalDec env st d = (st', r) →
        BigStepEvaluateDec true env st d (st', r)) ∧
    ∀ (ds : List Dec) (env : SemEnv Value) (st : State σ) (st' : State σ)
      (r : Result (SemEnv Value) Value),
      runEvalDecs env st ds = (st', r) →
        BigStepEvaluateDecs true env st ds (st', r) := by
  let P : Dec → Prop := fun d =>
    ∀ (st : State σ) (env : SemEnv Value) (st' : State σ)
      (r : Result (SemEnv Value) Value),
      runEvalDec env st d = (st', r) →
        BigStepEvaluateDec true env st d (st', r)
  let Q : List Dec → Prop := fun ds =>
    ∀ (env : SemEnv Value) (st : State σ) (st' : State σ)
      (r : Result (SemEnv Value) Value),
      runEvalDecs env st ds = (st', r) →
        BigStepEvaluateDecs true env st ds (st', r)
  have hP : ∀ d, P d := by
    intro d
    apply Dec.rec (motive_1 := P) (motive_2 := Q)
    · intro locs p e st env st' r h
      by_cases hcond : (patBindings p).Nodup ∧
          everyExp (oneConCheck env.c) e = true
      · simp only [runEvalDec, ite_eq_left hcond] at h
        cases hrun : runEval env e st with
        | mk s1 res =>
          cases res with
          | val v =>
            simp only [hrun] at h
            cases hpm : pmatch env.c s1.refs p v [] with
            | typeError =>
              simp only [hpm] at h
              rw [← h]
              exact BigStepEvaluateDec.dletTypeError true env p e v st s1
                locs ((evaluateRunEval env e (s1, .val v) st).mpr hrun)
                hcond.1 hcond.2 hpm
            | noMatch =>
              simp only [hpm] at h
              rw [← h]
              exact BigStepEvaluateDec.dletNoMatch true env p e v st s1
                locs ((evaluateRunEval env e (s1, .val v) st).mpr hrun)
                hcond.1 hcond.2 hpm
            | «match» env' =>
              simp only [hpm] at h
              rw [← h]
              exact BigStepEvaluateDec.dletMatch true env p e v env' st s1
                locs ((evaluateRunEval env e (s1, .val v) st).mpr hrun)
                hcond.1 hcond.2 hpm
          | err err =>
            simp only [hrun] at h
            rw [← h]
            exact BigStepEvaluateDec.dletErr true env p e err st s1 locs
              ((evaluateRunEval env e (s1, .err err) st).mpr hrun)
              hcond.1 hcond.2
      · simp only [runEvalDec, ite_eq_right hcond] at h
        rw [← h]
        exact BigStepEvaluateDec.dletBadBindings true env p e st locs hcond
    · intro locs funs st env st' r h
      by_cases hcond : (funs.map Prod.fst).Nodup ∧
          funs.all (fun (_, _, e) => everyExp (oneConCheck env.c) e) = true
      · simp only [runEvalDec, ite_eq_left hcond] at h
        rw [← h]
        exact BigStepEvaluateDec.dletrecOk true env funs st locs
          hcond.1 hcond.2
      · simp only [runEvalDec, ite_eq_right hcond] at h
        rw [← h]
        exact BigStepEvaluateDec.dletrecBad true env funs st locs hcond
    · intro locs tds st env st' r h
      by_cases hcond : tds.all checkDupCtors = true
      · simp only [runEvalDec, ite_eq_left hcond] at h
        rw [← h]
        exact BigStepEvaluateDec.dtypeOk true env tds st locs hcond
      · simp only [runEvalDec, ite_eq_right hcond] at h
        rw [← h]
        exact BigStepEvaluateDec.dtypeBad true env tds st locs hcond
    · intro locs tvs tn t st env st' r h
      simp only [runEvalDec] at h
      rw [← h]
      exact BigStepEvaluateDec.dtabbrev true env tvs tn t st locs
    · intro locs cn ts st env st' r h
      simp only [runEvalDec] at h
      rw [← h]
      exact BigStepEvaluateDec.dexn true env cn ts st locs
    · intro mn ds ih st env st' r h
      simp only [runEvalDec] at h
      cases hdecs : runEvalDecs env st ds with
      | mk s1 res =>
        cases res with
        | val newEnv =>
          simp only [hdecs] at h
          rw [← h]
          exact BigStepEvaluateDec.dmodVal true st s1 env ds mn newEnv
            (ih env st s1 (.val newEnv) hdecs)
        | err err =>
          simp only [hdecs] at h
          rw [← h]
          exact BigStepEvaluateDec.dmodErr true st s1 env ds mn err
            (ih env st s1 (.err err) hdecs)
    · intro lds ds ihL ihD st env st' r h
      simp only [runEvalDec] at h
      cases hlds : runEvalDecs env st lds with
      | mk s1 res =>
        cases res with
        | val newEnv =>
          simp only [hlds] at h
          have hdsEval := ihD (extendDecEnv newEnv env) s1 st' r h
          exact BigStepEvaluateDec.dlocalOk true st s1 env lds ds newEnv
            (st', r) (ihL env st s1 (.val newEnv) hlds) hdsEval
        | err err =>
          simp only [hlds] at h
          rw [← h]
          exact BigStepEvaluateDec.dlocalErr true st s1 env lds ds err
            (ihL env st s1 (.err err) hlds)
    · intro n st env st' r h
      simp only [runEvalDec] at h
      cases hdecl : declareEnv st.evalState env with
      | none =>
        simp only [hdecl] at h
        rw [← h]
        exact BigStepEvaluateDec.denvNone true env st n hdecl
      | some pair =>
        rcases pair with ⟨x, es'⟩
        simp only [hdecl] at h
        rw [← h]
        exact BigStepEvaluateDec.denvSome true env st x es' n hdecl
    · intro env st st' r h
      simp only [runEvalDecs] at h
      rw [← h]
      exact BigStepEvaluateDecs.nil true env st
    · intro d ds ihD ihDs env st st' r h
      simp only [runEvalDecs] at h
      cases hdec : runEvalDec env st d with
      | mk s1 res =>
        cases res with
        | val newEnv =>
          simp only [hdec] at h
          cases hdecs : runEvalDecs (extendDecEnv newEnv env) s1 ds with
          | mk s2 r2 =>
            simp only [hdecs] at h
            rw [← h]
            exact BigStepEvaluateDecs.consVal true st s1 s2 env d ds
              newEnv r2 (ihD st env s1 (.val newEnv) hdec)
              (ihDs (extendDecEnv newEnv env) s1 s2 r2 hdecs)
        | err err =>
          simp only [hdec] at h
          rw [← h]
          exact BigStepEvaluateDecs.consErr true st s1 env d ds err
            (ihD st env s1 (.err err) hdec)
  have hQ : ∀ ds, Q ds := by
    intro ds
    induction ds with
    | nil =>
      intro env st st' r h
      simp only [runEvalDecs] at h
      rw [← h]
      exact BigStepEvaluateDecs.nil true env st
    | cons d ds ih =>
      intro env st st' r h
      simp only [runEvalDecs] at h
      cases hdec : runEvalDec env st d with
      | mk s1 res =>
        cases res with
        | val newEnv =>
          simp only [hdec] at h
          cases hdecs : runEvalDecs (extendDecEnv newEnv env) s1 ds with
          | mk s2 r2 =>
            simp only [hdecs] at h
            rw [← h]
            exact BigStepEvaluateDecs.consVal true st s1 s2 env d ds
              newEnv r2 (hP d st env s1 (.val newEnv) hdec)
              (ih (extendDecEnv newEnv env) s1 s2 r2 hdecs)
        | err err =>
          simp only [hdec] at h
          rw [← h]
          exact BigStepEvaluateDecs.consErr true st s1 env d ds err
            (hP d st env s1 (.err err) hdec)
  exact ⟨hP, hQ⟩

/-- HOL `evaluate_dec_run_eval_dec` (`interpScript.sml:487-495`).
    Proof-length note: HOL's proof is 5 lines; this port is about 2.8x that
    (14 own lines), because Lean destructs the recursive result pair explicitly
    in both directions and routes through the specification and `decsDeterm`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "evaluate_dec_run_eval_dec" 487]
theorem evaluateDecRunEvalDec {σ : Type} (env : SemEnv Value) (d : Dec)
    (r : State σ × Result (SemEnv Value) Value) (st : State σ) :
    BigStepEvaluateDec true env st d r ↔ runEvalDec env st d = r := by
  constructor
  · intro h
    cases hrun : runEvalDec env st d with
    | mk st' res =>
      have hspec := runEvalDecsSpec.1 d st env st' res hrun
      have hr := (decsDeterm (σ := σ)).1 true env st d (st', res)
        hspec r h
      simpa [hrun] using hr
  · intro h
    cases hrun : runEvalDec env st d with
    | mk st' res =>
      rw [hrun] at h
      rw [← h]
      exact runEvalDecsSpec.1 d st env st' res hrun

/-- HOL `evaluate_decs_run_eval_decs` (`interpScript.sml:497-505`).
    Proof-length note: HOL's proof is 5 lines; this port is about 2.8x that
    (14 own lines), because Lean destructs the recursive result pair explicitly
    in both directions and routes through the specification and `decsDeterm`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/interpScript.sml"
  "evaluate_decs_run_eval_decs" 497]
theorem evaluateDecsRunEvalDecs {σ : Type} (env : SemEnv Value)
    (ds : List Dec) (r : State σ × Result (SemEnv Value) Value) (st : State σ) :
    BigStepEvaluateDecs true env st ds r ↔ runEvalDecs env st ds = r := by
  constructor
  · intro h
    cases hrun : runEvalDecs env st ds with
    | mk st' res =>
      have hspec := runEvalDecsSpec.2 ds env st st' res hrun
      have hr := (decsDeterm (σ := σ)).2 true env st ds (st', res)
        hspec r h
      simpa [hrun] using hr
  · intro h
    cases hrun : runEvalDecs env st ds with
    | mk st' res =>
      rw [hrun] at h
      rw [← h]
      exact runEvalDecsSpec.2 ds env st st' res hrun

end Flapjack.AltSemantics
