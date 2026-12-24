module

public import Flapjack.Compiler.Backend.Semantics.DataProps.EvaluateForce
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-! Control restoration for calls and their handlers. -/
namespace Flapjack.Compiler.Backend.DataSem
open Flapjack Flapjack.SemanticPrimitivesHOL

/-- A continuing call restores the caller's stack and handler. The recursive
premises are the value, exception and continuing cases of the general
evaluator invariant, which remains an open proof obligation. -/
theorem evaluate_call_stack_handler {C F : Type} (ret : Option (List Nat × NumSet)) (dest : Option Nat)
    (names : List Nat) (handler : Option (Nat × DataLang.Prog)) (state next : State C F)
    (valueControl : ∀ (body : DataLang.Prog) (entered finished : State C F) (values : List Value),
      entered.clock < state.clock → evaluate body entered = (some (.val values), finished) →
      finished.stack = entered.stack ∧ finished.handler = entered.handler)
    (raiseControl : ∀ (body : DataLang.Prog) (entered finished : State C F) (value : Value),
      entered.clock < state.clock → evaluate body entered = (some (.err (.raise value)), finished) →
      ∃ jumped, jumpExc entered = some jumped ∧ finished.stack = jumped.stack ∧ finished.handler = jumped.handler)
    (normalControl : ∀ (body : DataLang.Prog) (entered finished : State C F),
      entered.clock < state.clock → evaluate body entered = (none, finished) →
      finished.stack = entered.stack ∧ finished.handler = entered.handler)
    (run : evaluate (.call ret dest names handler) state = (none, next)) :
    next.stack = state.stack ∧ next.handler = state.handler := by
  rw [evaluate] at run
  simp only [typeError, timeoutError, fixClockEvaluate] at run
  case_eqs at run
  · rename_i x1 vals h1 x2 args body size h2 retv returns live hnd x3 env hcut hz
      x4 values hval hlen x5 next hpop
    simp [setVars]
    let entered := callEnv args size (pushEnv env handler.isSome (decClock state))
    have smaller : entered.clock < state.clock := by
      simp [entered, callEnv, pushEnv, decClock]
      omega
    let last := (evaluate body entered).snd
    have bodyRun : evaluate body entered = (some (Result.val values), last) :=
      Prod.ext hval rfl
    have control := valueControl body entered last values smaller bodyRun
    exact popEnv_call_preserves_control state last next args size env handler.isSome
      control.1 control.2 hpop
  · rename_i x1 vals h1 x2 args bodyCallee size h2 retv returns live hnd x3 env hcut hz
      x4 value handlerOpt name bodyHandler hvalerr
    let entered := callEnv args size
      (pushEnv env (some (name, bodyHandler)).isSome (decClock state))
    have smaller : entered.clock < state.clock := by
      simp [entered, callEnv, pushEnv, decClock]
      omega
    let last := (evaluate bodyCallee entered).snd
    have bodyRun : evaluate bodyCallee entered =
        (some (Result.err (ErrorResult.raise value)), last) :=
      Prod.ext hvalerr rfl
    obtain ⟨jumped, jumpRun, jumpStack, jumpHandler⟩ :=
      raiseControl bodyCallee entered last value smaller bodyRun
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
    have handlerRun : evaluate bodyHandler (setVar name value last) = (none, next) := by
      simpa [setVar, last, entered] using run
    have finalControl := normalControl bodyHandler (setVar name value last) next
      (by simpa [setVar] using lastClock) handlerRun
    constructor
    · simpa [setVar, jumpEq] using finalControl.1.trans jumpStack
    · simpa [setVar, jumpEq] using finalControl.2.trans jumpHandler

end Flapjack.Compiler.Backend.DataSem
