module

public import Flapjack.AltSemantics.BigStep
public import Flapjack.EvaluateProps
public import Flapjack.EvaluateProps.DoApp
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigStepPropsScript`: properties of the relational big-step semantics

Counterpart of `cakeml/semantics/alt_semantics/proofs/bigStepPropsScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

local macro "bigStepIgnoreCases" : tactic => `(tactic| (
  all_goals try assumption
  case lit => grind [BigStepEvaluate.lit]
  case raiseRval => grind [BigStepEvaluate.raiseRval]
  case raiseRerr => grind [BigStepEvaluate.raiseRerr]
  case handleRval => grind [BigStepEvaluate.handleRval]
  case handleMatch => grind [BigStepEvaluate.handleMatch]
  case handleAbort => grind [BigStepEvaluate.handleAbort]
  case handleNoMatch => grind [BigStepEvaluate.handleNoMatch]
  case conNone => grind [BigStepEvaluate.conNone]
  case conBadCheck => grind [BigStepEvaluate.conBadCheck]
  case conErr => grind [BigStepEvaluate.conErr]
  case varSome => grind [BigStepEvaluate.varSome]
  case varNone => grind [BigStepEvaluate.varNone]
  case fn => grind [BigStepEvaluate.fn]
  case appFunApp => grind [BigStepEvaluate.appFunApp]
  case appFunAppTimeout => grind [BigStepEvaluate.appFunAppTimeout]
  case appFunAppNone => grind [BigStepEvaluate.appFunAppNone]
  case appSimple =>
    intro ck env op es vs res s1 s2 refs' ffi' hlist happ hclass hlist_ih x y z
    refine BigStepEvaluate.appSimple ck env op es vs res
      { s1 with nextTypeStamp := x, nextExnStamp := y, evalState := z }
      { s2 with nextTypeStamp := x, nextExnStamp := y, evalState := z }
      refs' ffi' ?_ ?_ hclass
    · simpa only [Prod.fst, Prod.snd] using hlist_ih x y z
    · simpa only [State.refs, State.ffi] using happ
  case appForceBadRef => grind [BigStepEvaluate.appForceBadRef]
  case appForceNotThunk => grind [BigStepEvaluate.appForceNotThunk]
  case appForceNoApp => grind [BigStepEvaluate.appForceNoApp]
  case appForceEvaluated => grind [BigStepEvaluate.appForceEvaluated]
  case appForceTimeout => grind [BigStepEvaluate.appForceTimeout]
  case appForceErr => grind [BigStepEvaluate.appForceErr]
  case appForceUpdateNone => grind [BigStepEvaluate.appForceUpdateNone]
  case appForceUpdateSome =>
    intro ck env op es vs s1 s2 f env' e s3 vs2 refs hlist hclass hthunk happ
      hclock heval hupdate hlist_ih heval_ih x y z
    refine BigStepEvaluate.appForceUpdateSome ck env op es vs
      { s1 with nextTypeStamp := x, nextExnStamp := y, evalState := z }
      { s2 with nextTypeStamp := x, nextExnStamp := y, evalState := z }
      f env' e
      { s3 with nextTypeStamp := x, nextExnStamp := y, evalState := z }
      vs2 refs ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [Prod.fst, Prod.snd] using hlist_ih x y z
    · exact hclass
    · simpa only [State.refs] using hthunk
    · exact happ
    · simpa only [State.clock] using hclock
    · cases ck
      all_goals simpa using heval_ih x y z
    · simpa only [State.refs] using hupdate
  case appBad => grind [BigStepEvaluate.appBad]
  case appErr => grind [BigStepEvaluate.appErr]
  case logExp => grind [BigStepEvaluate.logExp]
  case logVal => grind [BigStepEvaluate.logVal]
  case logNone => grind [BigStepEvaluate.logNone]
  case logErr => grind [BigStepEvaluate.logErr]
  case ifExp => grind [BigStepEvaluate.ifExp]
  case ifNone => grind [BigStepEvaluate.ifNone]
  case ifErr => grind [BigStepEvaluate.ifErr]
  case matMatch => grind [BigStepEvaluate.matMatch]
  case matErr => grind [BigStepEvaluate.matErr]
  case matNoMatch => grind [BigStepEvaluate.matNoMatch]
  case letExp => grind [BigStepEvaluate.letExp]
  case letErr => grind [BigStepEvaluate.letErr]
  case letrecOk => grind [BigStepEvaluate.letrecOk]
  case letrecBad => grind [BigStepEvaluate.letrecBad]
  case tannot => grind [BigStepEvaluate.tannot]
  case lannot => grind [BigStepEvaluate.lannot]
  case nil => grind [BigStepEvaluateList.nil]
  case consVal => grind [BigStepEvaluateList.consVal]
  case consErr => grind [BigStepEvaluateList.consErr]
  case consTailErr => grind [BigStepEvaluateList.consTailErr]
  case nil => grind [BigStepEvaluateMatch.nil]
  case consMatch => grind [BigStepEvaluateMatch.consMatch]
  case consNoMatch => grind [BigStepEvaluateMatch.consNoMatch]
  case consTypeError => grind [BigStepEvaluateMatch.consTypeError]
  case consBadBindings => grind [BigStepEvaluateMatch.consBadBindings]
))

private theorem bigStepEvaluateNoNewTypesExns {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value),
      BigStepEvaluate ck env st e r →
        st.nextTypeStamp = r.1.nextTypeStamp ∧
        st.nextExnStamp = r.1.nextExnStamp ∧
        st.evalState = r.1.evalState := by
  intro ck env st e r h
  apply BigStepEvaluate.rec
    (motive_1 := fun _ _ st _ r _ =>
      st.nextTypeStamp = r.1.nextTypeStamp ∧
      st.nextExnStamp = r.1.nextExnStamp ∧
      st.evalState = r.1.evalState)
    (motive_2 := fun _ _ st _ r _ =>
      st.nextTypeStamp = r.1.nextTypeStamp ∧
      st.nextExnStamp = r.1.nextExnStamp ∧
      st.evalState = r.1.evalState)
    (motive_3 := fun _ _ st _ _ _ r _ =>
      st.nextTypeStamp = r.1.nextTypeStamp ∧
      st.nextExnStamp = r.1.nextExnStamp ∧
      st.evalState = r.1.evalState)
  close_cases => first | assumption | grind

private theorem bigStepEvaluateListNoNewTypesExns {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (es : List AstHOL.Exp)
      (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env st es r →
        st.nextTypeStamp = r.1.nextTypeStamp ∧
        st.nextExnStamp = r.1.nextExnStamp ∧
        st.evalState = r.1.evalState := by
  intro ck env st es r h
  apply BigStepEvaluateList.rec
    (motive_1 := fun _ _ st _ r _ =>
      st.nextTypeStamp = r.1.nextTypeStamp ∧
      st.nextExnStamp = r.1.nextExnStamp ∧
      st.evalState = r.1.evalState)
    (motive_2 := fun _ _ st _ r _ =>
      st.nextTypeStamp = r.1.nextTypeStamp ∧
      st.nextExnStamp = r.1.nextExnStamp ∧
      st.evalState = r.1.evalState)
    (motive_3 := fun _ _ st _ _ _ r _ =>
      st.nextTypeStamp = r.1.nextTypeStamp ∧
      st.nextExnStamp = r.1.nextExnStamp ∧
      st.evalState = r.1.evalState)
  close_cases => first | assumption | grind

private theorem bigStepEvaluateMatchNoNewTypesExns {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env st v pes err_v r →
        st.nextTypeStamp = r.1.nextTypeStamp ∧
        st.nextExnStamp = r.1.nextExnStamp ∧
        st.evalState = r.1.evalState := by
  intro ck env st v pes err_v r h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun _ _ st _ r _ =>
      st.nextTypeStamp = r.1.nextTypeStamp ∧
      st.nextExnStamp = r.1.nextExnStamp ∧
      st.evalState = r.1.evalState)
    (motive_2 := fun _ _ st _ r _ =>
      st.nextTypeStamp = r.1.nextTypeStamp ∧
      st.nextExnStamp = r.1.nextExnStamp ∧
      st.evalState = r.1.evalState)
    (motive_3 := fun _ _ st _ _ _ r _ =>
      st.nextTypeStamp = r.1.nextTypeStamp ∧
      st.nextExnStamp = r.1.nextExnStamp ∧
      st.evalState = r.1.evalState)
  close_cases => first | assumption | grind

/-- HOL `evaluate_no_new_types_exns`
    (`bigStepPropsScript.sml:13-28`).
    Proof-length note: HOL's proof is 2 lines; this port is about 23.5x that
    with the private `bigStepEvaluateNoNewTypesExns`,
    `bigStepEvaluateListNoNewTypesExns` and
    `bigStepEvaluateMatchNoNewTypesExns` mutual recursor helpers counted
    (2 own lines), because each relation's constructor cases are discharged
    by separate recursor applications. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigStepPropsScript.sml"
  "evaluate_no_new_types_exns" 13]
theorem evaluateNoNewTypesExns {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
        (r : State σ × Result Value Value),
      BigStepEvaluate ck env st e r →
        st.nextTypeStamp = r.1.nextTypeStamp ∧
        st.nextExnStamp = r.1.nextExnStamp ∧
        st.evalState = r.1.evalState) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (es : List AstHOL.Exp)
        (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env st es r →
        st.nextTypeStamp = r.1.nextTypeStamp ∧
        st.nextExnStamp = r.1.nextExnStamp ∧
        st.evalState = r.1.evalState) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env st v pes err_v r →
        st.nextTypeStamp = r.1.nextTypeStamp ∧
        st.nextExnStamp = r.1.nextExnStamp ∧
        st.evalState = r.1.evalState :=
  ⟨bigStepEvaluateNoNewTypesExns, bigStepEvaluateListNoNewTypesExns,
    bigStepEvaluateMatchNoNewTypesExns⟩

/-- HOL `opClass_11` (`bigStepPropsScript.sml:34-37`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigStepPropsScript.sml"
  "opClass_11" 34]
theorem opClass11 (op : Op) :
    (BigStepOpClass op .simple →
        ¬ BigStepOpClass op .force ∧ ¬ BigStepOpClass op .funApp) ∧
    (BigStepOpClass op .force →
        ¬ BigStepOpClass op .simple ∧ ¬ BigStepOpClass op .funApp) ∧
    (BigStepOpClass op .funApp →
        ¬ BigStepOpClass op .simple ∧ ¬ BigStepOpClass op .force) := by
  cases op
  all_goals grind [BigStepOpClass]

private theorem bigStepEvaluateIgnoresTypesExnsEval {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value),
      BigStepEvaluate ck env st e r →
        ∀ (x : Nat) (y : Nat) (z : Option EvalState),
          BigStepEvaluate ck env
            { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
            e
            ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
              r.2) := by
  intro ck env st e r h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env st e r _ =>
      ∀ (x : Nat) (y : Nat) (z : Option EvalState),
        BigStepEvaluate ck env
          { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
          e
          ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
            r.2))
    (motive_2 := fun ck env st es r _ =>
      ∀ (x : Nat) (y : Nat) (z : Option EvalState),
        BigStepEvaluateList ck env
          { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
          es
          ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
            r.2))
    (motive_3 := fun ck env st v pes err_v r _ =>
      ∀ (x : Nat) (y : Nat) (z : Option EvalState),
        BigStepEvaluateMatch ck env
          { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
          v pes err_v
          ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
            r.2))
  bigStepIgnoreCases

private theorem bigStepEvaluateListIgnoresTypesExnsEval {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (es : List AstHOL.Exp)
      (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env st es r →
        ∀ (x : Nat) (y : Nat) (z : Option EvalState),
          BigStepEvaluateList ck env
            { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
            es
            ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
              r.2) := by
  intro ck env st es r h
  apply BigStepEvaluateList.rec
    (motive_1 := fun ck env st e r _ =>
      ∀ (x : Nat) (y : Nat) (z : Option EvalState),
        BigStepEvaluate ck env
          { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
          e
          ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
            r.2))
    (motive_2 := fun ck env st es r _ =>
      ∀ (x : Nat) (y : Nat) (z : Option EvalState),
        BigStepEvaluateList ck env
          { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
          es
          ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
            r.2))
    (motive_3 := fun ck env st v pes err_v r _ =>
      ∀ (x : Nat) (y : Nat) (z : Option EvalState),
        BigStepEvaluateMatch ck env
          { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
          v pes err_v
          ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
            r.2))
  bigStepIgnoreCases

private theorem bigStepEvaluateMatchIgnoresTypesExnsEval {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env st v pes err_v r →
        ∀ (x : Nat) (y : Nat) (z : Option EvalState),
          BigStepEvaluateMatch ck env
            { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
            v pes err_v
            ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
              r.2) := by
  intro ck env st v pes err_v r h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun ck env st e r _ =>
      ∀ (x : Nat) (y : Nat) (z : Option EvalState),
        BigStepEvaluate ck env
          { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
          e
          ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
            r.2))
    (motive_2 := fun ck env st es r _ =>
      ∀ (x : Nat) (y : Nat) (z : Option EvalState),
        BigStepEvaluateList ck env
          { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
          es
          ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
            r.2))
    (motive_3 := fun ck env st v pes err_v r _ =>
      ∀ (x : Nat) (y : Nat) (z : Option EvalState),
        BigStepEvaluateMatch ck env
          { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
          v pes err_v
          ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
            r.2))
  bigStepIgnoreCases

/-- HOL `evaluate_ignores_types_exns_eval`
    (`bigStepPropsScript.sml:42-62`).
    Proof-length note: HOL's proof is 3 lines; this port is about 36.7x that
    with the three private mutual recursor helpers
    `bigStepEvaluateIgnoresTypesExnsEval`,
    `bigStepEvaluateListIgnoresTypesExnsEval` and
    `bigStepEvaluateMatchIgnoresTypesExnsEval` counted (26 own lines), because
    the simultaneous three-part inductive statement needs explicit constructor
    cases for each relation; `bigStepIgnoreCases` is this file's Lean macro,
    not HOL's, and HOL uses `rw` and `metis_tac`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigStepPropsScript.sml"
  "evaluate_ignores_types_exns_eval" 42]
theorem evaluateIgnoresTypesExnsEval {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
        (r : State σ × Result Value Value),
      BigStepEvaluate ck env st e r →
        ∀ (x : Nat) (y : Nat) (z : Option EvalState),
          BigStepEvaluate ck env
            { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
            e
            ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
              r.2)) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (es : List AstHOL.Exp)
        (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env st es r →
        ∀ (x : Nat) (y : Nat) (z : Option EvalState),
          BigStepEvaluateList ck env
            { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
            es
            ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
              r.2)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env st v pes err_v r →
        ∀ (x : Nat) (y : Nat) (z : Option EvalState),
          BigStepEvaluateMatch ck env
            { st with nextTypeStamp := x, nextExnStamp := y, evalState := z }
            v pes err_v
            ({ r.1 with nextTypeStamp := x, nextExnStamp := y, evalState := z },
              r.2) :=
  ⟨bigStepEvaluateIgnoresTypesExnsEval,
    bigStepEvaluateListIgnoresTypesExnsEval,
    bigStepEvaluateMatchIgnoresTypesExnsEval⟩

private theorem declareEnv_some_ne_none {env : SemEnv Value}
    {state : Option EvalState} {x : Value} {es' : Option EvalState}
    (h : declareEnv state env = some (x, es')) :
    state ≠ none ∧ es' ≠ none := by
  cases state with
  | none => simp [declareEnv] at h
  | some state =>
      cases state with
      | evalDecs state =>
          simp only [declareEnv, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨by simp, by
            rw [← h.2]
            simp⟩
      | evalOracle state =>
          unfold declareEnv at h
          cases hlook : state.envs[state.generation]? with
          | none =>
              simp [hlook, bind, Option.bind] at h
          | some generation =>
              simp only [hlook, bind, Option.bind, Option.some.injEq,
                Prod.mk.injEq] at h
              exact ⟨by simp, by
                rw [← h.2]
                simp⟩

private theorem bigStepEvaluateEvalStatePair {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
      (st' : State σ) (res : Result Value Value),
      BigStepEvaluate ck env st e (st', res) → st.evalState = st'.evalState := by
  intro ck env st e st' res h
  exact ((evaluateNoNewTypesExns (σ := σ)).1 ck env st e (st', res) h).2.2

private theorem bigStepEvaluateDecEvalState {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d r →
        (st.evalState = none ↔ r.1.evalState = none) := by
  intro ck env st d r h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env st d r (_ : BigStepEvaluateDec ck env st d r) =>
      (st.evalState = none ↔ r.1.evalState = none))
    (motive_2 := fun env st ds r (_ : BigStepEvaluateDecs ck env st ds r) =>
      (st.evalState = none ↔ r.1.evalState = none))
  close_cases => first
    | assumption
    | grind [declareEnv_some_ne_none, bigStepEvaluateEvalStatePair]

private theorem bigStepEvaluateDecsEvalState {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds r →
        (st.evalState = none ↔ r.1.evalState = none) := by
  intro ck env st ds r h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun env st d r (_ : BigStepEvaluateDec ck env st d r) =>
      (st.evalState = none ↔ r.1.evalState = none))
    (motive_2 := fun env st ds r (_ : BigStepEvaluateDecs ck env st ds r) =>
      (st.evalState = none ↔ r.1.evalState = none))
  close_cases => first
    | assumption
    | grind [declareEnv_some_ne_none, bigStepEvaluateEvalStatePair]

/-- HOL `evaluate_dec_eval_state`
    (`bigStepPropsScript.sml:69-73`).
    Proof-length note: HOL's proof is 3 lines; this port is about 13.7x that
    with the private `bigStepEvaluateDecEvalState`,
    `bigStepEvaluateDecsEvalState`, `bigStepEvaluateEvalStatePair` and
    `declareEnv_some_ne_none` helpers counted (1 own line), because the two
    declaration recursors are discharged separately and share the evaluation
    and declare-environment facts. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigStepPropsScript.sml"
  "evaluate_dec_eval_state" 69]
theorem evaluateDecEvalState {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
        (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d r →
        (st.evalState = none ↔ r.1.evalState = none)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds r →
        (st.evalState = none ↔ r.1.evalState = none) :=
  ⟨bigStepEvaluateDecEvalState, bigStepEvaluateDecsEvalState⟩

private theorem bigStepEvaluateIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value),
      BigStepEvaluate ck env st e r → ioEventsMonoHOL st.ffi r.1.ffi := by
  intro ck env st e r h
  apply BigStepEvaluate.rec
    (motive_1 := fun _ _ st _ r _ => ioEventsMonoHOL st.ffi r.1.ffi)
    (motive_2 := fun _ _ st _ r _ => ioEventsMonoHOL st.ffi r.1.ffi)
    (motive_3 := fun _ _ st _ _ _ r _ => ioEventsMonoHOL st.ffi r.1.ffi)
  close_cases => first
    | assumption
    | grind [ioEventsMonoHOL_refl, ioEventsMonoHOL_trans,
        Flapjack.EvaluateProps.doApp_ioEventsMono]

private theorem bigStepEvaluateIoEventsMonoPair {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
      (st' : State σ) (res : Result Value Value),
      BigStepEvaluate ck env st e (st', res) → ioEventsMonoHOL st.ffi st'.ffi := by
  intro ck env st e st' res h
  exact bigStepEvaluateIoEventsMono ck env st e (st', res) h

private theorem bigStepEvaluateListIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (es : List AstHOL.Exp)
      (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env st es r → ioEventsMonoHOL st.ffi r.1.ffi := by
  intro ck env st es r h
  apply BigStepEvaluateList.rec
    (motive_1 := fun _ _ st _ r _ => ioEventsMonoHOL st.ffi r.1.ffi)
    (motive_2 := fun _ _ st _ r _ => ioEventsMonoHOL st.ffi r.1.ffi)
    (motive_3 := fun _ _ st _ _ _ r _ => ioEventsMonoHOL st.ffi r.1.ffi)
  close_cases => first
    | assumption
    | grind [ioEventsMonoHOL_refl, ioEventsMonoHOL_trans,
        Flapjack.EvaluateProps.doApp_ioEventsMono]

private theorem bigStepEvaluateMatchIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env st v pes err_v r →
        ioEventsMonoHOL st.ffi r.1.ffi := by
  intro ck env st v pes err_v r h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun _ _ st _ r _ => ioEventsMonoHOL st.ffi r.1.ffi)
    (motive_2 := fun _ _ st _ r _ => ioEventsMonoHOL st.ffi r.1.ffi)
    (motive_3 := fun _ _ st _ _ _ r _ => ioEventsMonoHOL st.ffi r.1.ffi)
  close_cases => first
    | assumption
    | grind [ioEventsMonoHOL_refl, ioEventsMonoHOL_trans,
        Flapjack.EvaluateProps.doApp_ioEventsMono]

/-- HOL `big_evaluate_io_events_mono`
    (`bigStepPropsScript.sml:80-89`).
    Proof-length note: HOL's proof is 11 lines; this port is about 2.6x that
    with the private `bigStepEvaluateIoEventsMono`,
    `bigStepEvaluateListIoEventsMono` and
    `bigStepEvaluateMatchIoEventsMono` helpers counted (2 own lines), because
    each relation's constructor cases are discharged by a separate recursor. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigStepPropsScript.sml"
  "big_evaluate_io_events_mono" 80]
theorem bigEvaluateIoEventsMono {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
        (r : State σ × Result Value Value),
      BigStepEvaluate ck env st e r → ioEventsMonoHOL st.ffi r.1.ffi) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (es : List AstHOL.Exp)
        (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env st es r → ioEventsMonoHOL st.ffi r.1.ffi) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env st v pes err_v r → ioEventsMonoHOL st.ffi r.1.ffi :=
  ⟨bigStepEvaluateIoEventsMono, bigStepEvaluateListIoEventsMono,
    bigStepEvaluateMatchIoEventsMono⟩

private theorem bigStepEvaluateDecIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d r → ioEventsMonoHOL st.ffi r.1.ffi := by
  intro ck env st d r h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env st d r (_ : BigStepEvaluateDec ck env st d r) =>
      ioEventsMonoHOL st.ffi r.1.ffi)
    (motive_2 := fun env st ds r (_ : BigStepEvaluateDecs ck env st ds r) =>
      ioEventsMonoHOL st.ffi r.1.ffi)
  close_cases => first
    | assumption
    | grind [ioEventsMonoHOL_refl, ioEventsMonoHOL_trans,
        bigStepEvaluateIoEventsMonoPair]

private theorem bigStepEvaluateDecsIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds r → ioEventsMonoHOL st.ffi r.1.ffi := by
  intro ck env st ds r h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun env st d r (_ : BigStepEvaluateDec ck env st d r) =>
      ioEventsMonoHOL st.ffi r.1.ffi)
    (motive_2 := fun env st ds r (_ : BigStepEvaluateDecs ck env st ds r) =>
      ioEventsMonoHOL st.ffi r.1.ffi)
  close_cases => first
    | assumption
    | grind [ioEventsMonoHOL_refl, ioEventsMonoHOL_trans,
        bigStepEvaluateIoEventsMonoPair]

/-- HOL `evaluate_dec_io_events_mono`
    (`bigStepPropsScript.sml:104-110`).
    Proof-length note: HOL's proof is 3 lines; this port is about 10.7x that
    with the private `bigStepEvaluateDecIoEventsMono`,
    `bigStepEvaluateDecsIoEventsMono`, `bigStepEvaluateIoEventsMono` and
    `bigStepEvaluateIoEventsMonoPair` helpers counted (1 own line), because the
    two declaration recursors are discharged separately and reuse the
    expression monotonicity helper. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigStepPropsScript.sml"
  "evaluate_dec_io_events_mono" 104]
theorem evaluateDecIoEventsMono {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
        (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d r → ioEventsMonoHOL st.ffi r.1.ffi) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds r → ioEventsMonoHOL st.ffi r.1.ffi :=
  ⟨bigStepEvaluateDecIoEventsMono, bigStepEvaluateDecsIoEventsMono⟩

end Flapjack.AltSemantics
