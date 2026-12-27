module

public import Flapjack.SemanticsHOL
public import Flapjack.AltSemantics.BigSmallEquiv.DecProps
public import Flapjack.AltSemantics.ItreeSemanticsEquiv
public import Flapjack.AltSemantics.ItreeSemanticsProps

@[expose] public section

/-!
# `alt_semanticsScript`: the top-level semantics relations

Counterpart of
`cakeml/semantics/alt_semantics/proofs/alt_semanticsScript.sml`.
-/

namespace Flapjack.AltSemantics

open Classical
open Flapjack Flapjack.AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
open Flapjack.SemanticsHOL

private theorem evaluateProgWithClock_eq_iff {σ : Type}
    (st : State σ) (env : SemEnv Value) (clock : Nat) (prog : List Dec)
    (ffi : HolFfiState σ) (res : Result (SemEnv Value) Value) :
    evaluateProgWithClock st env clock prog = (ffi, res) ↔
      ∃ st' : State σ,
        EvaluateHOL.evaluateDecs { st with clock := clock } env prog =
          (st', res) ∧
        st'.ffi = ffi := by
  unfold evaluateProgWithClock
  cases hdec : EvaluateHOL.evaluateDecs { st with clock := clock } env prog with
  | mk st' r =>
      dsimp only
      constructor
      · intro h
        injection h with hffi hres
        subst r
        exact ⟨st', rfl, hffi⟩
      · rintro ⟨st'', hEq, hffi⟩
        injection hEq with hst hres
        rw [hres]
        rw [← hst] at hffi
        exact Prod.ext hffi rfl

private def terminationMatch (outcome : HolOutcome)
    (res : Result (SemEnv Value) Value) : Prop :=
  match res with
  | .err (.abort (.ffiError event)) => outcome = .ffiOutcome event
  | _ => res ≠ .err (.abort .timeoutError) ∧ outcome = .success

private theorem terminationConditionForward {outcome : HolOutcome}
    {res : Result (SemEnv Value) Value}
    (hMatch : terminationMatch outcome res)
    (hNeType : res ≠ .err (.abort .typeError)) :
    if outcome = .success then
      ∃ (ex : Value) (env' : SemEnv Value),
        res = .val env' ∨ res = .err (.raise ex)
    else
      ∃ f : HolFinalEvent, outcome = .ffiOutcome f ∧
        res = .err (.abort (.ffiError f)) := by
  cases outcome with
  | success =>
      rw [ite_eq_left rfl]
      cases res with
      | val env' =>
          exact ⟨Value.conv none [], env', Or.inl rfl⟩
      | err err =>
          cases err with
          | raise ex =>
              exact ⟨ex, emptyDecEnv, Or.inr rfl⟩
          | abort ab =>
              cases ab with
              | typeError =>
                  exact absurd rfl hNeType
              | timeoutError =>
                  exact absurd rfl hMatch.1
              | ffiError event =>
                  unfold terminationMatch at hMatch
                  cases hMatch
  | resourceLimitHit =>
      have hne : ¬ (HolOutcome.resourceLimitHit = .success) := by
        intro h
        cases h
      rw [ite_eq_right hne]
      cases res with
      | val env' =>
          unfold terminationMatch at hMatch
          cases hMatch.2
      | err err =>
          cases err with
          | raise ex =>
              unfold terminationMatch at hMatch
              cases hMatch.2
          | abort ab =>
              cases ab with
              | typeError =>
                  unfold terminationMatch at hMatch
                  cases hMatch.2
              | timeoutError =>
                  unfold terminationMatch at hMatch
                  exact absurd rfl hMatch.1
              | ffiError event =>
                  unfold terminationMatch at hMatch
                  cases hMatch
  | ffiOutcome f0 =>
      have hne : ¬ (HolOutcome.ffiOutcome f0 = .success) := by
        intro h
        cases h
      rw [ite_eq_right hne]
      cases res with
      | val env' =>
          unfold terminationMatch at hMatch
          cases hMatch.2
      | err err =>
          cases err with
          | raise ex =>
              unfold terminationMatch at hMatch
              cases hMatch.2
          | abort ab =>
              cases ab with
              | typeError =>
                  unfold terminationMatch at hMatch
                  cases hMatch.2
              | timeoutError =>
                  unfold terminationMatch at hMatch
                  exact absurd rfl hMatch.1
              | ffiError event =>
                  unfold terminationMatch at hMatch
                  exact ⟨event, hMatch, rfl⟩

private theorem terminationConditionBackward {outcome : HolOutcome}
    {res : Result (SemEnv Value) Value} {ex : Value} {env' : SemEnv Value}
    (hIf : if outcome = .success then
      res = .val env' ∨ res = .err (.raise ex)
    else
      ∃ f : HolFinalEvent, outcome = .ffiOutcome f ∧
        res = .err (.abort (.ffiError f))) :
    terminationMatch outcome res ∧ res ≠ .err (.abort .typeError) := by
  cases outcome with
  | success =>
      rw [ite_eq_left rfl] at hIf
      rcases hIf with hval | hraise
      · subst res
        simp [terminationMatch]
      · subst res
        simp [terminationMatch]
  | resourceLimitHit =>
      have hne : ¬ (HolOutcome.resourceLimitHit = .success) := by
        intro h
        cases h
      rw [ite_eq_right hne] at hIf
      rcases hIf with ⟨f, hout, _⟩
      unfold terminationMatch
      simp only [hout]
      cases hout
  | ffiOutcome f0 =>
      have hne : ¬ (HolOutcome.ffiOutcome f0 = .success) := by
        intro h
        cases h
      rw [ite_eq_right hne] at hIf
      rcases hIf with ⟨f, hout, hres⟩
      subst res
      unfold terminationMatch
      exact ⟨hout, by simp⟩

private theorem smallDeclDivergesEqTracePrefix {σ : Type} (st : State σ)
    (env : SemEnv Value) (prog : List Dec) :
    smallDeclDiverges env (st, .decl (.dlocal [] prog), []) ↔
      ∀ n : Nat, ∃ io : List HolIoEvent,
        tracePrefix n (itreeFfi st) (holItreeOf st env prog) = (io, none) := by
  constructor
  · intro hdiv n
    have hno : ∀ b : State σ × Result (SemEnv Value) Value,
        ¬ smallEvalDec env (st, .decl (.dlocal [] prog), []) b :=
      (smallDeclTotal (α := σ) env (st, .decl (.dlocal [] prog), [])).mpr hdiv
    have hnoLocal : ∀ b : State σ × Result (SemEnv Value) Value,
        ¬ SmallEvalDecs env st prog b := by
      intro b hb
      exact hno b
        ((congrFun (holSmallEvalDecsEqDlocal env st prog) b).mpr hb)
    cases htr : tracePrefix n (itreeFfi st) (holItreeOf st env prog) with
    | mk io res =>
        cases res with
        | none => exact ⟨io, rfl⟩
        | some r =>
            cases r with
            | termination =>
                obtain ⟨st', e, v, heval, _⟩ :=
                  holTracePrefixSmallEvalDecsTermination n st env prog io htr
                rcases heval with hval | hraise
                · exact absurd hval (hnoLocal (st', .val e))
                · exact absurd hraise (hnoLocal (st', .err (.raise v)))
            | error =>
                obtain ⟨st', hev⟩ :=
                  holTracePrefixSmallEvalDecsTypeError n st env prog io htr
                exact absurd hev (hnoLocal _)
            | finalFFI ev out =>
                rcases ev with ⟨s, conf, ws⟩
                obtain ⟨st', hev, _⟩ :=
                  holTracePrefixSmallEvalDecsFfiError n st env prog io
                    s conf ws out htr
                exact absurd hev (hnoLocal _)
  · intro hall
    by_contra hndiv
    have hnotAll : ¬ (∀ b : State σ × Result (SemEnv Value) Value,
        ¬ smallEvalDec env (st, .decl (.dlocal [] prog), []) b) := by
      intro h
      exact hndiv
        ((smallDeclTotal (α := σ) env (st, .decl (.dlocal [] prog), [])).mp h)
    obtain ⟨b, hb⟩ := not_forall.mp hnotAll
    have hb' := Classical.not_not.mp hb
    obtain ⟨st', res⟩ := b
    have hsmall : SmallEvalDecs env st prog (st', res) :=
      (congrFun (holSmallEvalDecsEqDlocal env st prog) (st', res)).mp hb'
    cases res with
    | val e =>
        obtain ⟨n, io, htr, _⟩ :=
          holSmallEvalDecsTracePrefixTermination env st prog st' e
            (Value.conv none []) (Or.inl hsmall)
        obtain ⟨_, hnone⟩ := hall n
        rw [htr] at hnone
        have hsnd : some ItreeResult.termination = (none : Option ItreeResult) :=
          congrArg (fun p : List HolIoEvent × Option ItreeResult => p.2) hnone
        cases hsnd
    | err err =>
        cases err with
        | raise v =>
            obtain ⟨n, io, htr, _⟩ :=
              holSmallEvalDecsTracePrefixTermination env st prog st' emptyDecEnv
                v (Or.inr hsmall)
            obtain ⟨_, hnone⟩ := hall n
            rw [htr] at hnone
            have hsnd : some ItreeResult.termination =
                (none : Option ItreeResult) :=
              congrArg (fun p : List HolIoEvent × Option ItreeResult => p.2)
                hnone
            cases hsnd
        | abort ab =>
            cases ab with
            | typeError =>
                obtain ⟨n, io, htr, _⟩ :=
                  holSmallEvalDecsTracePrefixTypeError env st prog st' hsmall
                obtain ⟨_, hnone⟩ := hall n
                rw [htr] at hnone
                have hsnd : some ItreeResult.error =
                    (none : Option ItreeResult) :=
                  congrArg (fun p : List HolIoEvent × Option ItreeResult => p.2)
                    hnone
                cases hsnd
            | timeoutError =>
                have hbig : BigStepEvaluateDecs false env st prog
                    (st', .err (.abort .timeoutError)) :=
                  (smallBigDecsEquiv (σ := σ) (α := Unit) env st ()
                    (st', .err (.abort .timeoutError)) prog).mpr hsmall
                have hne := (bigDecUnclockedNoTimeout (σ := σ)).2 false env st prog
                  (st', .err (.abort .timeoutError)) hbig (by simp)
                exact hne rfl
            | ffiError ev =>
                rcases ev with ⟨s, conf, ws, out⟩
                obtain ⟨n, io, htr, _⟩ :=
                  holSmallEvalDecsTracePrefixFfiError env st prog st' s conf ws
                    out hsmall
                obtain ⟨_, hnone⟩ := hall n
                rw [htr] at hnone
                have hsnd : some (ItreeResult.finalFFI (s, conf, ws) out) =
                    (none : Option ItreeResult) :=
                  congrArg (fun p : List HolIoEvent × Option ItreeResult => p.2)
                    hnone
                cases hsnd

private theorem bigStepDecsClockTimeoutIff {σ : Type} (st : State σ)
    (env : SemEnv Value) (prog : List Dec) (hnone : st.evalState = none) :
    (∀ clock : Nat, ∃ ffi : HolFfiState σ,
        evaluateProgWithClock st env clock prog =
          (ffi, .err (.abort .timeoutError))) ↔
      ∀ k : Nat, ∃ st' : State σ,
        BigStepEvaluateDecs true env { st with clock := k } prog
          (st', .err (.abort .timeoutError)) := by
  constructor
  · intro hall k
    obtain ⟨ffi, hEq⟩ := hall k
    rcases (evaluateProgWithClock_eq_iff (σ := σ) st env k prog ffi
      (.err (.abort .timeoutError))).mp hEq with ⟨st', hDec, _⟩
    have hnone' : ({ st with clock := k } : State σ).evalState = none := by
      simpa using hnone
    exact ⟨st', (functionalEvaluateDecs (σ := σ)
      { st with clock := k } env prog st' (.err (.abort .timeoutError))
      hnone').mp hDec⟩
  · intro hall clock
    obtain ⟨st', hBig⟩ := hall clock
    have hnone' : ({ st with clock := clock } : State σ).evalState = none := by
      simpa using hnone
    have hDec : EvaluateHOL.evaluateDecs { st with clock := clock } env prog =
        (st', .err (.abort .timeoutError)) :=
      (functionalEvaluateDecs (σ := σ) { st with clock := clock } env prog
        st' (.err (.abort .timeoutError)) hnone').mpr hBig
    refine ⟨st'.ffi, ?_⟩
    rw [evaluateProgWithClock_eq_iff]
    exact ⟨st', hDec, rfl⟩

private theorem bigStepDecsDivergenceFamily {σ : Type} (st : State σ)
    (env : SemEnv Value) (prog : List Dec) (hnone : st.evalState = none) :
    (fun events : HolLList HolIoEvent =>
      ∃ clock : Nat,
        HolLList.fromList
            (evaluateProgWithClock st env clock prog).1.ioEvents = events) =
    (fun l : HolLList HolIoEvent =>
      ∃ s : State σ,
        l = HolLList.fromList s.ffi.ioEvents ∧
          ∃ (k : Nat) (r : Result (SemEnv Value) Value),
            BigStepEvaluateDecs true env { st with clock := k } prog (s, r)) := by
  funext l
  apply propext
  constructor
  · rintro ⟨clock, hEq⟩
    have hEq' := hEq
    simp only [evaluateProgWithClock] at hEq'
    cases hdec : EvaluateHOL.evaluateDecs { st with clock := clock } env prog with
    | mk s r =>
        simp only [hdec] at hEq'
        have hnone' : ({ st with clock := clock } : State σ).evalState = none := by
          simpa using hnone
        have hBig := (functionalEvaluateDecs (σ := σ)
          { st with clock := clock } env prog s r hnone').mp hdec
        exact ⟨s, hEq'.symm, clock, r, hBig⟩
  · rintro ⟨s, hl, k, r, hBig⟩
    have hnone' : ({ st with clock := k } : State σ).evalState = none := by
      simpa using hnone
    have hDec : EvaluateHOL.evaluateDecs { st with clock := k } env prog =
        (s, r) :=
      (functionalEvaluateDecs (σ := σ) { st with clock := k } env prog s r
        hnone').mpr hBig
    refine ⟨k, ?_⟩
    simp only [evaluateProgWithClock, hDec]
    exact hl.symm

/-- HOL `big_step_semantics` (`alt_semanticsScript.sml:13-78`).
    Proof-length note: HOL's proof is 43 lines; this port is 111 own lines
    plus 154 private-helper lines (265 total, about 6.2x), because the
    termination outcome/result split, `evaluateProgWithClock` decoding,
    clock conversion and divergence-set equality are written explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/alt_semanticsScript.sml"
  "big_step_semantics" 13]
theorem bigStepSemantics {σ : Type} (st : State σ) (env : SemEnv Value)
    (prog : List Dec) (outcome : HolOutcome) (ioList : List HolIoEvent)
    (ioTrace : HolLList HolIoEvent) :
    st.evalState = none →
      (semanticsProg st env prog (.terminate outcome ioList) ↔
        ∃ (st' : State σ) (res : Result (SemEnv Value) Value) (ex : Value)
          (env' : SemEnv Value),
          BigStepEvaluateDecs false env st prog (st', res) ∧
          st'.ffi.ioEvents = ioList ∧
          (if outcome = .success then
            res = .val env' ∨ res = .err (.raise ex)
          else
            ∃ f : HolFinalEvent, outcome = .ffiOutcome f ∧
              res = .err (.abort (.ffiError f)))) ∧
      (semanticsProg st env prog (.diverge ioTrace) ↔
        (∀ k : Nat, ∃ st' : State σ,
          BigStepEvaluateDecs true env { st with clock := k } prog
            (st', .err (.abort .timeoutError))) ∧
        HolLList.lprefixLub
          (fun l : HolLList HolIoEvent =>
            ∃ s : State σ,
              l = HolLList.fromList s.ffi.ioEvents ∧
              ∃ (k : Nat) (r : Result (SemEnv Value) Value),
                BigStepEvaluateDecs true env { st with clock := k } prog (s, r))
          ioTrace) ∧
      (semanticsProg st env prog .fail ↔
        ∃ st' : State σ,
          BigStepEvaluateDecs false env st prog
            (st', .err (.abort .typeError))) := by
  intro hnone
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hs
      simp only [semanticsProg] at hs
      rcases hs with ⟨clock, ffi, res, hEq, hMatch, hEvents, hNeType⟩
      rcases (evaluateProgWithClock_eq_iff (σ := σ) st env clock prog ffi res).mp hEq with
        ⟨st0, hDecEq, hFfi⟩
      have hnone' : ({ st with clock := clock } : State σ).evalState = none := by
        simpa using hnone
      have hBig := (functionalEvaluateDecs (σ := σ)
        { st with clock := clock } env prog st0 res hnone').mp hDecEq
      change terminationMatch outcome res at hMatch
      have hCond := terminationConditionForward (outcome := outcome)
        (res := res) hMatch hNeType
      have hNeTimeout : res ≠ .err (.abort .timeoutError) := by
        by_cases hsuc : outcome = .success
        · rw [ite_eq_left hsuc] at hCond
          rcases hCond with ⟨_, _, hval | hraise⟩
          · rw [hval]
            simp
          · rw [hraise]
            simp
        · rw [ite_eq_right hsuc] at hCond
          rcases hCond with ⟨f, _, hres⟩
          rw [hres]
          simp
      have hFalse := (evaluateDecsClockedToUnclocked (σ := σ)).2 env
        { st with clock := clock } prog st0 res ⟨hBig, hNeTimeout⟩ st.clock
      rw [withClockWithClock, withSameClock st] at hFalse
      let st' : State σ := { st0 with clock := st.clock }
      have hFalse' : BigStepEvaluateDecs false env st prog (st', res) := hFalse
      have hstFfi : st'.ffi = ffi := by
        simp only [st', hFfi]
      have hevents : st'.ffi.ioEvents = ioList := by
        rw [hstFfi]
        exact hEvents.symm
      by_cases hsuc : outcome = .success
      · rw [ite_eq_left hsuc] at hCond
        rcases hCond with ⟨ex, env', hres | hres⟩
        · refine ⟨st', res, ex, env', hFalse', hevents, ?_⟩
          rw [ite_eq_left hsuc]
          exact Or.inl hres
        · refine ⟨st', res, ex, env', hFalse', hevents, ?_⟩
          rw [ite_eq_left hsuc]
          exact Or.inr hres
      · rw [ite_eq_right hsuc] at hCond
        rcases hCond with ⟨f, hout, hres⟩
        refine ⟨st', res, Value.conv none [], emptyDecEnv, hFalse', hevents, ?_⟩
        rw [ite_eq_right hsuc]
        exact ⟨f, hout, hres⟩
    · rintro ⟨st', res, ex, env', hBig, hEvents, hIf⟩
      obtain ⟨c, c', hTrue⟩ :=
        (evaluateDecsUnclockedToClocked (σ := σ)).2 env st prog st' res hBig
      have hnone' : ({ st with clock := c } : State σ).evalState = none := by
        simpa using hnone
      have hDec : EvaluateHOL.evaluateDecs { st with clock := c } env prog =
          ({ st' with clock := c' }, res) :=
        (functionalEvaluateDecs (σ := σ) { st with clock := c } env prog
          ({ st' with clock := c' }) res hnone').mpr hTrue
      have hProg : evaluateProgWithClock st env c prog =
          (({ st' with clock := c' }).ffi, res) := by
        simp only [evaluateProgWithClock, hDec]
      have hCond := terminationConditionBackward (outcome := outcome)
        (res := res) (ex := ex) (env' := env') hIf
      refine ⟨c, ({ st' with clock := c' }).ffi, res, hProg, hCond.1, ?_, hCond.2⟩
      simpa using hEvents.symm
  · constructor
    · intro hs
      simp only [semanticsProg] at hs
      rcases hs with ⟨hall, hlub⟩
      refine ⟨(bigStepDecsClockTimeoutIff st env prog hnone).mp hall, ?_⟩
      rw [← bigStepDecsDivergenceFamily st env prog hnone]
      exact hlub
    · rintro ⟨hall, hlub⟩
      refine ⟨(bigStepDecsClockTimeoutIff st env prog hnone).mpr hall, ?_⟩
      rw [bigStepDecsDivergenceFamily st env prog hnone]
      exact hlub
  · constructor
    · intro hs
      simp only [semanticsProg] at hs
      rcases hs with ⟨clock, hres⟩
      have hEq := hres
      simp only [evaluateProgWithClock] at hEq
      cases hdec : EvaluateHOL.evaluateDecs { st with clock := clock } env prog with
      | mk s r =>
          simp only [hdec] at hEq
          have hnone' : ({ st with clock := clock } : State σ).evalState = none := by
            simpa using hnone
          have hBig := (functionalEvaluateDecs (σ := σ)
            { st with clock := clock } env prog s r hnone').mp hdec
          have hNeTimeout : r ≠ .err (.abort .timeoutError) := by
            rw [hEq]
            simp
          have hFalse := (evaluateDecsClockedToUnclocked (σ := σ)).2 env
            { st with clock := clock } prog s r ⟨hBig, hNeTimeout⟩ st.clock
          rw [withClockWithClock, withSameClock st] at hFalse
          rw [hEq] at hFalse
          exact ⟨{ s with clock := st.clock }, hFalse⟩
    · rintro ⟨st', hBig⟩
      obtain ⟨c, c', hTrue⟩ :=
        (evaluateDecsUnclockedToClocked (σ := σ)).2 env st prog st'
          (.err (.abort .typeError)) hBig
      have hnone' : ({ st with clock := c } : State σ).evalState = none := by
        simpa using hnone
      have hDec : EvaluateHOL.evaluateDecs { st with clock := c } env prog =
          ({ st' with clock := c' }, .err (.abort .typeError)) :=
        (functionalEvaluateDecs (σ := σ) { st with clock := c } env prog
          ({ st' with clock := c' }) (.err (.abort .typeError)) hnone').mpr hTrue
      refine ⟨c, ?_⟩
      simp only [evaluateProgWithClock, hDec]

/-- HOL `small_step_semantics` (`alt_semanticsScript.sml:80-104`).
    Proof-length note: HOL's proof is 4 lines; this port is 33 lines (about
    8.2x), because the three equivalences are rewritten through the tagged
    `bigStepSemantics` and `smallBigDecsEquiv` with explicit branch splits
    for the divergence cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/alt_semanticsScript.sml"
  "small_step_semantics" 80]
theorem smallStepSemantics {σ : Type} (st : State σ) (env : SemEnv Value)
    (prog : List Dec) (outcome : HolOutcome) (ioList : List HolIoEvent)
    (ioTrace : HolLList HolIoEvent) :
    st.evalState = none →
      (semanticsProg st env prog (.terminate outcome ioList) ↔
        ∃ (st' : State σ) (res : Result (SemEnv Value) Value) (ex : Value)
          (env' : SemEnv Value),
          SmallEvalDecs env st prog (st', res) ∧
          st'.ffi.ioEvents = ioList ∧
          (if outcome = .success then
            res = .val env' ∨ res = .err (.raise ex)
          else
            ∃ f : HolFinalEvent, outcome = .ffiOutcome f ∧
              res = .err (.abort (.ffiError f)))) ∧
      (semanticsProg st env prog (.diverge ioTrace) ↔
        smallDeclDiverges env (st, .decl (.dlocal [] prog), []) ∧
        HolLList.lprefixLub
          (fun l : HolLList HolIoEvent =>
            ∃ s : SmallDeclState σ,
              l = HolLList.fromList s.1.ffi.ioEvents ∧
              Relation.ReflTransGen (smallDeclStepReln env)
                (st, .decl (.dlocal [] prog), []) s)
          ioTrace) ∧
      (semanticsProg st env prog .fail ↔
        ∃ st' : State σ,
          SmallEvalDecs env st prog (st', .err (.abort .typeError))) := by
  intro hnone
  have hBig := bigStepSemantics st env prog outcome ioList ioTrace hnone
  have hDecEq : ∀ (st' : State σ) (r : Result (SemEnv Value) Value),
      BigStepEvaluateDecs false env st prog (st', r) ↔
        SmallEvalDecs env st prog (st', r) := by
    intro st' r
    exact smallBigDecsEquiv (σ := σ) (α := Unit) env st () (st', r) prog
  refine ⟨?_, ?_, ?_⟩
  · rw [hBig.1]
    constructor
    · rintro ⟨st', res, ex, env', h1, h2, h3⟩
      exact ⟨st', res, ex, env', (hDecEq st' res).mp h1, h2, h3⟩
    · rintro ⟨st', res, ex, env', h1, h2, h3⟩
      exact ⟨st', res, ex, env', (hDecEq st' res).mpr h1, h2, h3⟩
  · rw [hBig.2.1]
    have hclock := (decsDivergesBigClocked (σ := σ) env st prog)
    have hdiv := (smallBigDecsEquivDiverge (σ := σ) env st prog)
    rw [← hclock, ← hdiv]
    by_cases hd : BigStepDecsDiverges env st prog
    · have hlub :=
        lprefixLubBigSmall (σ := σ) st env prog ⟨hnone, hd⟩
      rw [hlub]
    · constructor
      · rintro ⟨hd', _⟩
        exact absurd hd' hd
      · rintro ⟨hd', _⟩
        exact absurd hd' hd
  · rw [hBig.2.2]
    constructor
    · rintro ⟨st', h1⟩
      exact ⟨st', (hDecEq st' (.err (.abort .typeError))).mp h1⟩
    · rintro ⟨st', h1⟩
      exact ⟨st', (hDecEq st' (.err (.abort .typeError))).mpr h1⟩

/-- HOL `itree_semantics` (`alt_semanticsScript.sml:106-202`).
    Proof-length note: HOL's proof is 76 lines; this port is 152 own lines
    plus 99 private-helper lines (251 total, about 3.3x), because the
    small-step termination, divergence and type-error branches, the
    trace-prefix divergence equality and the `lprefix` relation directions
    are written explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/alt_semanticsScript.sml"
  "itree_semantics" 106]
theorem itreeSemantics {σ : Type} (st : State σ) (env : SemEnv Value)
    (prog : List Dec) (outcome : HolOutcome) (ioList : List HolIoEvent)
    (ioTrace : HolLList HolIoEvent) :
    st.evalState = none →
      (semanticsProg st env prog (.terminate outcome ioList) ↔
        ∃ (n : Nat) (io : List HolIoEvent) (res : ItreeResult),
          tracePrefix n (itreeFfi st) (holItreeOf st env prog) =
            (io, some res) ∧
          ioList = st.ffi.ioEvents ++ io ∧
          (if outcome = .success then
            res = .termination
          else
            ∃ (s : HolFfiName) (conf ws : List (BitVec 8))
              (f : HolFfiOutcome),
              outcome = .ffiOutcome (HolFinalEvent.mk s conf ws f) ∧
              res = .finalFFI (s, conf, ws) f)) ∧
      (semanticsProg st env prog (.diverge ioTrace) ↔
        (∀ n : Nat, ∃ io : List HolIoEvent,
          tracePrefix n (itreeFfi st) (holItreeOf st env prog) = (io, none)) ∧
        HolLList.lprefixLub
          (fun l : HolLList HolIoEvent =>
            ∃ io : List HolIoEvent,
              l = HolLList.fromList (st.ffi.ioEvents ++ io) ∧
              ∃ (n : Nat) (res : Option ItreeResult),
                tracePrefix n (itreeFfi st) (holItreeOf st env prog) =
                  (io, res))
          ioTrace) ∧
      (semanticsProg st env prog .fail ↔
        ∃ (n : Nat) (io : List HolIoEvent),
          tracePrefix n (itreeFfi st) (holItreeOf st env prog) =
            (io, some .error)) := by
  intro hnone
  have hSmall := smallStepSemantics st env prog outcome ioList ioTrace hnone
  refine ⟨?_, ?_, ?_⟩
  · rw [hSmall.1]
    constructor
    · rintro ⟨st', res, ex, env', hsmall, hio, hIf⟩
      by_cases hsuc : outcome = .success
      · rw [ite_eq_left hsuc] at hIf
        rcases hIf with hval | hraise
        · rw [hval] at hsmall
          obtain ⟨n, io, htr, hioev⟩ :=
            holSmallEvalDecsTracePrefixTermination env st prog st' env' ex
              (Or.inl hsmall)
          refine ⟨n, io, .termination, htr, ?_, ?_⟩
          · rw [← hio]
            exact hioev
          · rw [ite_eq_left hsuc]
        · rw [hraise] at hsmall
          obtain ⟨n, io, htr, hioev⟩ :=
            holSmallEvalDecsTracePrefixTermination env st prog st' emptyDecEnv
              ex (Or.inr hsmall)
          refine ⟨n, io, .termination, htr, ?_, ?_⟩
          · rw [← hio]
            exact hioev
          · rw [ite_eq_left hsuc]
      · rw [ite_eq_right hsuc] at hIf
        rcases hIf with ⟨f, hout, hres⟩
        rcases f with ⟨s, conf, ws, fo⟩
        rw [hres] at hsmall
        obtain ⟨n, io, htr, hioev⟩ :=
          holSmallEvalDecsTracePrefixFfiError env st prog st' s conf ws fo hsmall
        refine ⟨n, io, .finalFFI (s, conf, ws) fo, htr, ?_, ?_⟩
        · rw [← hio]
          exact hioev
        · rw [ite_eq_right hsuc]
          exact ⟨s, conf, ws, fo, hout, rfl⟩
    · rintro ⟨n, io, res, htr, hioList, hIf⟩
      by_cases hsuc : outcome = .success
      · rw [ite_eq_left hsuc] at hIf
        rw [hIf] at htr
        obtain ⟨st', e, v, hev, hioev⟩ :=
          holTracePrefixSmallEvalDecsTermination n st env prog io htr
        rcases hev with hval | hraise
        · refine ⟨st', .val e, Value.conv none [], e, hval, ?_, ?_⟩
          · rw [hioev]
            exact hioList.symm
          · rw [ite_eq_left hsuc]
            exact Or.inl rfl
        · refine ⟨st', .err (.raise v), v, emptyDecEnv, hraise, ?_, ?_⟩
          · rw [hioev]
            exact hioList.symm
          · rw [ite_eq_left hsuc]
            exact Or.inr rfl
      · rw [ite_eq_right hsuc] at hIf
        rcases hIf with ⟨s, conf, ws, fo, hout, hres⟩
        rw [hres] at htr
        obtain ⟨st', hsmall, hioev⟩ :=
          holTracePrefixSmallEvalDecsFfiError n st env prog io s conf ws fo htr
        refine ⟨st', .err (.abort (.ffiError (HolFinalEvent.mk s conf ws fo))),
          Value.conv none [], emptyDecEnv, hsmall, ?_, ?_⟩
        · rw [hioev]
          exact hioList.symm
        · rw [ite_eq_right hsuc]
          exact ⟨HolFinalEvent.mk s conf ws fo, hout, rfl⟩
  · rw [hSmall.2.1]
    have hdivEq := smallDeclDivergesEqTracePrefix st env prog
    rw [hdivEq]
    by_cases hA : ∀ n : Nat, ∃ io : List HolIoEvent,
        tracePrefix n (itreeFfi st) (holItreeOf st env prog) = (io, none)
    · let Bsmall : HolLList HolIoEvent → Prop := fun l =>
        ∃ s : SmallDeclState σ,
          l = HolLList.fromList s.1.ffi.ioEvents ∧
          Relation.ReflTransGen (smallDeclStepReln env)
            (st, .decl (.dlocal [] prog), []) s
      let Btrace : HolLList HolIoEvent → Prop := fun l =>
        ∃ io : List HolIoEvent,
          l = HolLList.fromList (st.ffi.ioEvents ++ io) ∧
          ∃ (n : Nat) (res : Option ItreeResult),
            tracePrefix n (itreeFfi st) (holItreeOf st env prog) = (io, res)
      have hchainSmall : HolLList.lprefixChain Bsmall :=
        lprefixChainRTCDeclStepReln (α := σ) env
          (st, .decl (.dlocal [] prog), [])
      have hchainTrace : HolLList.lprefixChain Btrace := by
        have h := holLprefixChainTracePrefix (α := ItreeResult) (β := σ)
          st.ffi.ioEvents st.ffi.oracle st.ffi.ffiState
          (holItreeOf st env prog)
        have hpred : (fun l : HolLList HolIoEvent =>
            ∃ (n : Nat) (res : Option ItreeResult) (io : List HolIoEvent),
              l = HolLList.fromList (st.ffi.ioEvents ++ io) ∧
              tracePrefix n (st.ffi.oracle, st.ffi.ffiState)
                (holItreeOf st env prog) = (io, res)) = Btrace := by
          funext l
          apply propext
          constructor
          · rintro ⟨n, res, io, hl, htr⟩
            exact ⟨io, hl, n, res, htr⟩
          · rintro ⟨io, hl, n, res, htr⟩
            exact ⟨n, res, io, hl, htr⟩
        rw [hpred] at h
        exact h
      have hr12 : HolLList.lprefixRel Bsmall Btrace := by
        intro l1 hl1
        rcases hl1 with ⟨s, hl1, hrtc⟩
        rcases s with ⟨st', dev, dcs⟩
        obtain ⟨n, io, htr, hioev⟩ :=
          holDeclStepTracePrefixIoEvents env st prog st' dev dcs hrtc
        refine ⟨HolLList.fromList (st.ffi.ioEvents ++ io), ?_, ?_⟩
        · refine ⟨io, rfl, n, none, ?_⟩
          exact htr
        · rw [hl1, hioev]
          exact HolLList.lprefix_refl _
      have hr21 : HolLList.lprefixRel Btrace Bsmall := by
        intro l2 hl2
        rcases hl2 with ⟨io, hl2, n, res, htr⟩
        obtain ⟨io', hnone⟩ := hA n
        have hresNone : res = none := by
          have hp : (io, res) = (io', none) := htr.symm.trans hnone
          exact congrArg Prod.snd hp
        have htrNone : tracePrefix n (itreeFfi st)
            (holItreeOf st env prog) = (io, none) := by
          simpa [hresNone] using htr
        obtain ⟨st', dev, dcs, hrtc, hioev⟩ :=
          holTracePrefixDeclStepIoEvents n st env prog io htrNone
        refine ⟨HolLList.fromList st'.ffi.ioEvents, ?_, ?_⟩
        · exact ⟨(st', dev, dcs), rfl, hrtc⟩
        · rw [hl2]
          rw [← hioev]
          exact HolLList.lprefix_refl _
      have hequiv := HolLList.IMP_equiv_lprefix_chain hchainSmall hchainTrace
        hr12 hr21
      have hl := HolLList.lprefix_lub_equiv_chain (ll := ioTrace)
        hchainSmall hchainTrace hequiv
      constructor
      · rintro ⟨_, h⟩
        exact ⟨hA, hl.mp h⟩
      · rintro ⟨_, h⟩
        exact ⟨hA, hl.mpr h⟩
    · constructor
      · rintro ⟨hA', _⟩
        exact absurd hA' hA
      · rintro ⟨hA', _⟩
        exact absurd hA' hA
  · rw [hSmall.2.2]
    constructor
    · rintro ⟨st', hsmall⟩
      obtain ⟨n, io, htr, _⟩ :=
        holSmallEvalDecsTracePrefixTypeError env st prog st' hsmall
      exact ⟨n, io, htr⟩
    · rintro ⟨n, io, htr⟩
      obtain ⟨st', hsmall⟩ :=
        holTracePrefixSmallEvalDecsTypeError n st env prog io htr
      exact ⟨st', hsmall⟩
