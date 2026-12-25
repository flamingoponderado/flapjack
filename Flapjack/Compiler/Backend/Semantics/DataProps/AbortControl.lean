module

public import Flapjack.Compiler.Backend.Semantics.DataProps.ValueLocals
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-! Control-state invariant for non-type-error aborts. -/
namespace Flapjack.Compiler.Backend.DataSem
open Flapjack Flapjack.SemanticPrimitivesHOL

/-- A non-type-error abort clears both locals and stack. This auxiliary
invariant is not the full HOL evaluator stack theorem. -/
theorem evaluate_abort_control {C F : Type} (program : DataLang.Prog) (state next : State C F)
    (reason : Abort) (notType : reason ≠ .typeError)
    (run : evaluate program state = (some (.err (.abort reason)), next)) :
    next.locals = .ln ∧ next.stack = [] := by
  cases program with
  | skip => simp [evaluate] at run
  | move dest src => simp only [evaluate] at run; split at run <;> simp_all
  | assign dest op names live =>
    simp only [evaluate] at run
    repeat' (split at run <;> try simp_all [flushState, installSfs])
    all_goals obtain ⟨_, rfl⟩ := run; exact ⟨rfl, rfl⟩
  | tick =>
    simp only [evaluate] at run
    split at run <;> simp_all [flushState]
    obtain ⟨_, rfl⟩ := run
    exact ⟨rfl, rfl⟩
  | makeSpace amount names => simp only [evaluate] at run; split at run <;> simp_all
  | raise name => simp only [evaluate] at run; repeat' (split at run <;> simp_all)
  | «return» names => simp only [evaluate] at run; split at run <;> simp_all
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
        exact evaluate_abort_control second mid next reason notType run
      | some outcome =>
        cases outcome with
        | val returned => simp at run
        | err error =>
          cases error with
          | raise value => simp at run
          | abort r =>
            simp at run
            obtain ⟨rfl, rfl⟩ := run
            exact evaluate_abort_control first state _ _ notType firstRun
  | ifThenElse name yes no =>
    simp only [evaluate] at run
    split at run
    · simp_all
    · split at run
      · exact evaluate_abort_control yes state next reason notType run
      · split at run
        · exact evaluate_abort_control no state next reason notType run
        · simp_all
  | force ret label src =>
    simp only [evaluate, typeError, timeoutError, flushState] at run
    case_eqs at run
    all_goals
      first
      | exact ⟨rfl, rfl⟩
      | try simp only [fixClockEvaluate] at *
        have hfst := ‹(evaluate _ _).fst = some (.err (.abort _))›
        cases hr : evaluate _ _ with
        | mk outcome last =>
          rw [hr] at hfst
          change outcome = some (.err (.abort reason)) at hfst
          subst outcome
          exact evaluate_abort_control _ _ _ _ notType hr
  | call ret dest names handler =>
    simp only [evaluate, typeError, timeoutError, flushState] at run
    case_eqs at run
    all_goals
      first
      | exact ⟨rfl, rfl⟩
      | exact evaluate_abort_control _ _ _ _ notType run
      | try simp only [fixClockEvaluate] at *
        have hfst := ‹(evaluate _ _).fst = some (.err (.abort _))›
        cases hr : evaluate _ _ with
        | mk outcome last =>
          rw [hr] at hfst
          change outcome = some (.err (.abort reason)) at hfst
          subst outcome
          exact evaluate_abort_control _ _ _ _ notType hr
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
