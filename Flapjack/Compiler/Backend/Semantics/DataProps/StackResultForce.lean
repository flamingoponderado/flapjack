module

public import Flapjack.Compiler.Backend.Semantics.DataProps.StackResultPrimitive
public import Flapjack.Compiler.Backend.Semantics.DataProps.JumpPush
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-! Result-sensitive control for forced thunk execution. -/
namespace Flapjack.Compiler.Backend.DataSem
open Flapjack Flapjack.SemanticPrimitivesHOL

/-- The result invariant transfers between entry states with identical stack
and handler. This auxiliary lemma has no direct HOL counterpart. -/
theorem stackResult_transport {C F : Type} (source entered next : State C F)
    (result : Option (Result (List Value) Value))
    (stack : entered.stack = source.stack) (handler : entered.handler = source.handler)
    (control : stackResult entered result next) : stackResult source result next := by
  cases result with
  | none => exact ⟨control.1.trans stack, control.2.trans handler⟩
  | some result =>
    cases result with
    | val values => exact ⟨control.1.trans stack, control.2.trans handler⟩
    | err error =>
      cases error with
      | abort reason => trivial
      | raise value =>
        obtain ⟨jumped, run, afterStack, afterHandler, afterLocals⟩ := control
        let oldJump := { source with stack := jumped.stack, handler := jumped.handler, locals := jumped.locals, localsSize := jumped.localsSize }
        refine ⟨oldJump, jumpExc_transport entered source jumped stack.symm handler.symm run, ?_, ?_, ?_⟩
        · simpa [oldJump] using afterStack
        · simpa [oldJump] using afterHandler
        · simpa [oldJump] using afterLocals

/-- The full result invariant for a force follows from the invariant for
thunk bodies at smaller clocks. This is auxiliary induction infrastructure,
not yet a port of the general HOL evaluator theorem. -/
theorem evaluate_force_stackResult {C F : Type} (ret : Option (Nat × NumSet)) (label src : Nat)
    (state next : State C F) (result : Option (Result (List Value) Value))
    (bodyIH : ∀ (body : DataLang.Prog) (entered finished : State C F) (outcome : Option (Result (List Value) Value)),
      entered.clock < state.clock → evaluate body entered = (outcome, finished) → stackResult entered outcome finished)
    (run : evaluate (.force ret label src) state = (result, next)) : stackResult state result next := by
  cases result with
  | none =>
    apply evaluate_force_stack_handler ret label src state next
    · intro body entered finished values smaller called
      exact bodyIH body entered finished (some (.val values)) smaller called
    · exact run
  | some result =>
    rw [evaluate] at run
    simp only [typeError, timeoutError, fixClockEvaluate] at run
    case_eqs at run
    all_goals simp [stackResult]
    · simp [flushState]
    · rename_i x1 value h1 x2 function h2 x3 args body size h3 retv hz x4 resultv hval
      let entered := callEnv args size (decClock state)
      have smaller : entered.clock < state.clock := by
        simp [entered, callEnv, decClock]
        omega
      let last := (evaluate body entered).snd
      have bodyRun : evaluate body entered = (some resultv, last) := Prod.ext hval rfl
      have control := bodyIH body entered last (some resultv) smaller bodyRun
      exact stackResult_transport state entered last (some resultv) rfl rfl control
    · rename_i x1 value h1 x2 function h2 x3 args body size h3 retv dest names x4 env h4 hz
        x5 errorv hval
      cases errorv with
      | abort reason => trivial
      | raise raised =>
        let entered := callEnv args size (pushEnv env false (decClock state))
        have smaller : entered.clock < state.clock := by
          simp [entered, callEnv, pushEnv, decClock]
          omega
        let last := (evaluate body entered).snd
        have bodyRun : evaluate body entered =
            (some (Result.err (ErrorResult.raise raised)), last) := Prod.ext hval rfl
        have bodyControl := bodyIH body entered last
          (some (Result.err (ErrorResult.raise raised))) smaller bodyRun
        obtain ⟨jumped, jumpRun, afterStack, afterHandler, afterLocals⟩ := bodyControl
        obtain ⟨original, originalRun, jumpedStack, jumpedHandler, jumpedLocals⟩ :=
          jumpExc_callEnv_push_noHandler_inv_locals state jumped env args size jumpRun
        exact ⟨original, originalRun, afterStack.trans jumpedStack,
          afterHandler.trans jumpedHandler, afterLocals.trans jumpedLocals⟩

end Flapjack.Compiler.Backend.DataSem
