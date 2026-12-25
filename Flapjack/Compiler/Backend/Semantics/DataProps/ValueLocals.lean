module

public import Flapjack.Compiler.Backend.Semantics.DataProps.StackResultAll
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-! Local-environment invariant for value-returning data evaluations. -/
namespace Flapjack.Compiler.Backend.DataSem
open Flapjack Flapjack.SemanticPrimitivesHOL

/-- A value-returning evaluation clears its local environment. This is an
auxiliary specialization of the source's stopped-evaluation invariant. -/
theorem evaluate_value_locals {C F : Type} (program : DataLang.Prog) (state next : State C F)
    (values : List Value) (run : evaluate program state = (some (.val values), next)) : next.locals = .ln := by
  cases program with
  | skip => simp [evaluate] at run
  | move dest src => simp only [evaluate] at run; split at run <;> simp_all
  | assign dest op names live =>
    simp only [evaluate] at run
    repeat' (split at run <;> try simp_all)
  | tick => simp only [evaluate] at run; split at run <;> simp_all
  | makeSpace amount names => simp only [evaluate] at run; split at run <;> simp_all
  | raise name => simp only [evaluate] at run; repeat' (split at run <;> simp_all)
  | «return» names =>
    simp only [evaluate] at run
    split at run <;> simp_all [flushState]
    obtain ⟨_, rfl⟩ := run
    rfl
  | seq first second =>
    rw [evaluate, fixClockEvaluate] at run
    cases firstRun : evaluate first state with
    | mk outcome mid =>
      rw [firstRun] at run
      cases outcome with
      | none =>
        have bound := evaluate_clock_le first state
        rw [firstRun] at bound
        change mid.clock ≤ state.clock at bound
        exact evaluate_value_locals second mid next values run
      | some outcome =>
        cases outcome with
        | err error => simp at run
        | val returned =>
          simp only [Prod.mk.injEq, Option.some.injEq, Result.val.injEq] at run
          obtain ⟨rfl, rfl⟩ := run
          exact evaluate_value_locals first state _ _ firstRun
  | ifThenElse name yes no =>
    simp only [evaluate] at run
    split at run
    · simp_all
    · split at run
      · exact evaluate_value_locals yes state next values run
      · split at run
        · exact evaluate_value_locals no state next values run
        · simp_all
  | force ret label src =>
    simp only [evaluate, typeError, timeoutError, flushState] at run
    case_eqs at run
    all_goals
      first
      | rfl
      | have hfst := ‹(evaluate _ _).fst = some (.val _)›
        cases hr : evaluate _ _ with
        | mk outcome last =>
          rw [hr] at hfst
          change outcome = some (.val values) at hfst
          subst outcome
          exact evaluate_value_locals _ _ _ _ hr
  | call ret dest names handler =>
    simp only [evaluate, typeError, timeoutError, flushState] at run
    case_eqs at run
    all_goals
      first
      | exact evaluate_value_locals _ _ _ _ run
      | have hfst := ‹(evaluate _ _).fst = some (.val _)›
        cases hr : evaluate _ _ with
        | mk outcome last =>
          rw [hr] at hfst
          change outcome = some (.val values) at hfst
          subst outcome
          exact evaluate_value_locals _ _ _ _ hr
termination_by (state.clock, sizeOf program)
decreasing_by
  all_goals subst program
  all_goals simp_wf
  all_goals try simp only [callEnv, decClock, pushEnv, setVar] at *
  all_goals try simp only [fixClock]
  all_goals try (apply Prod.Lex.left; omega)
  all_goals try (apply Prod.Lex.right; omega)
  omega

end Flapjack.Compiler.Backend.DataSem
