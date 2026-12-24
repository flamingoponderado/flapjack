module

public import Flapjack.Compiler.Backend.Semantics.DataProps.StackResultForce
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-! Result-sensitive control for calls and exception handlers. -/
namespace Flapjack.Compiler.Backend.DataSem
open Flapjack Flapjack.SemanticPrimitivesHOL

/-- The result invariant for a call follows from the invariant for callee
and handler evaluations at smaller clocks. This is auxiliary induction
infrastructure, not yet the general HOL evaluator theorem. -/
theorem evaluate_call_stackResult {C F : Type} (ret : Option (List Nat × NumSet)) (dest : Option Nat)
    (names : List Nat) (handler : Option (Nat × DataLang.Prog)) (state next : State C F)
    (result : Option (Result (List Value) Value))
    (bodyIH : ∀ (body : DataLang.Prog) (entered finished : State C F) (outcome : Option (Result (List Value) Value)),
      entered.clock < state.clock → evaluate body entered = (outcome, finished) → stackResult entered outcome finished)
    (run : evaluate (.call ret dest names handler) state = (result, next)) : stackResult state result next := by
  cases result with
  | none =>
    apply evaluate_call_stack_handler ret dest names handler state next
    · intro body entered finished values smaller called
      exact bodyIH body entered finished (some (.val values)) smaller called
    · intro body entered finished value smaller called
      have raised := bodyIH body entered finished (some (.err (.raise value))) smaller called
      obtain ⟨jumped, jumpRun, stack, handler, _⟩ := raised
      exact ⟨jumped, jumpRun, stack, handler⟩
    · intro body entered finished smaller called
      exact bodyIH body entered finished none smaller called
    · exact run
  | some result =>
    rw [evaluate] at run
    simp only [typeError, timeoutError, fixClockEvaluate] at run
    case_eqs at run
    all_goals simp [stackResult]
    · rename_i x1 vals h1 x2 args body size h2 retv hnone hz x3 resultv hval
      let entered := callEnv args size (decClock state)
      have smaller : entered.clock < state.clock := by
        simp [entered, callEnv, decClock]
        omega
      let last := (evaluate body entered).snd
      have bodyRun : evaluate body entered = (some resultv, last) := Prod.ext hval rfl
      have control := bodyIH body entered last (some resultv) smaller bodyRun
      exact stackResult_transport state entered last (some resultv) rfl rfl control
    · rename_i x1 vals h1 x2 args body size h2 retv returns live hnd x3 env hcut hz x4
        value handlerOpt hval
      let entered := callEnv args size
        (pushEnv env (none : Option (Nat × DataLang.Prog)).isSome (decClock state))
      have smaller : entered.clock < state.clock := by
        simp [entered, callEnv, pushEnv, decClock]
        omega
      let last := (evaluate body entered).snd
      have bodyRun : evaluate body entered =
          (some (Result.err (ErrorResult.raise value)), last) := Prod.ext hval rfl
      have bodyControl := bodyIH body entered last
        (some (Result.err (ErrorResult.raise value))) smaller bodyRun
      obtain ⟨jumped, jumpRun, afterStack, afterHandler, afterLocals⟩ := bodyControl
      obtain ⟨original, originalRun, jumpedStack, jumpedHandler, jumpedLocals⟩ :=
        jumpExc_callEnv_push_noHandler_inv_locals state jumped env args size jumpRun
      exact ⟨original, originalRun, afterStack.trans jumpedStack,
        afterHandler.trans jumpedHandler, afterLocals.trans jumpedLocals⟩
    · rename_i x1 vals h1 x2 args bodyCallee size h2 retv returns live hnd x3 env hcut hz x4
        value handlerOpt name bodyHandler hval
      let entered := callEnv args size
        (pushEnv env (some (name, bodyHandler)).isSome (decClock state))
      have smaller : entered.clock < state.clock := by
        simp [entered, callEnv, pushEnv, decClock]
        omega
      let last := (evaluate bodyCallee entered).snd
      have bodyRun : evaluate bodyCallee entered =
          (some (Result.err (ErrorResult.raise value)), last) := Prod.ext hval rfl
      have bodyControl := bodyIH bodyCallee entered last
        (some (Result.err (ErrorResult.raise value))) smaller bodyRun
      obtain ⟨jumped, jumpRun, afterStack, afterHandler, _⟩ := bodyControl
      have expected := jumpExc_callEnv_push_handler state args size env
      have jumpEq : jumped =
          { entered with
            stack := state.stack
            handler := state.handler
            locals := env
            localsSize := state.localsSize } := by
        apply Option.some.inj
        rw [← jumpRun]
        simpa [entered] using expected
      have lastClock : last.clock < state.clock := by
        have bound := evaluate_clock_le bodyCallee entered
        rw [bodyRun] at bound
        exact Nat.lt_of_le_of_lt bound smaller
      have handlerRun : evaluate bodyHandler (setVar name value last) = (some result, next) := by
        simpa [setVar, last, entered] using run
      have handlerControl := bodyIH bodyHandler (setVar name value last) next (some result)
        (by simpa [setVar] using lastClock) handlerRun
      apply stackResult_transport state (setVar name value last) next (some result)
      · simpa [setVar, jumpEq] using afterStack
      · simpa [setVar, jumpEq] using afterHandler
      · exact handlerControl
    · rename_i x1 vals h1 x2 args body size h2 retv returns live hnd x3 env hcut hz x4
        errorv hnoraise hval
      cases errorv with
      | abort reason => trivial
      | raise raised => exact (hnoraise raised rfl).elim

end Flapjack.Compiler.Backend.DataSem
