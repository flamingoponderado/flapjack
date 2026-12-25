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
    · have hval := ‹(evaluate _ (callEnv _ _ (decClock state))).fst = some _›
      have smaller : (decClock state).clock < state.clock := by
        simp only [decClock]
        omega
      have bodyRun := Prod.ext (y := (_, _)) hval rfl
      have control := bodyIH _ _ _ _ (by exact smaller) bodyRun
      exact stackResult_transport state (callEnv _ _ (decClock state)) _ _ rfl rfl control
    · have hval := ‹(evaluate _ (callEnv _ _ (pushEnv _ false _))).fst = some (.err _)›
      rename ErrorResult Value => errorv
      cases errorv with
      | abort reason => trivial
      | raise raised =>
        have smaller : (decClock state).clock < state.clock := by
          simp only [decClock]
          omega
        have bodyRun := Prod.ext (y := (_, _)) hval rfl
        obtain ⟨jumped, jumpRun, afterStack, afterHandler, afterLocals⟩ :=
          bodyIH _ _ _ _ (by exact smaller) bodyRun
        obtain ⟨original, originalRun, jumpedStack, jumpedHandler, jumpedLocals⟩ :=
          jumpExc_callEnv_push_noHandler_inv_locals state jumped _ _ _ jumpRun
        exact ⟨original, originalRun, afterStack.trans jumpedStack,
          afterHandler.trans jumpedHandler, afterLocals.trans jumpedLocals⟩

end Flapjack.Compiler.Backend.DataSem
