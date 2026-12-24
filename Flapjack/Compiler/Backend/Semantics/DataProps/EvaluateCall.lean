module

public import Flapjack.Compiler.Backend.Semantics.DataProps.EvaluateForce
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-! Control restoration for calls and their handlers. -/
namespace Flapjack.Compiler.Backend.DataSem
open Flapjack Flapjack.SemanticPrimitivesHOL

/-- A successful continuing call restores control after installing the return
values; Flapjack infrastructure for the call handler branch. -/
private theorem evaluate_call_stack_handler_value {C F : Type}
    {state next : State C F} {handler : Option (Nat × DataLang.Prog)}
    {args : List Value} {body : DataLang.Prog} {size : Option Nat} {env : Spt Value}
    {returns : List Nat} {values : List Value}
    (valueControl : ∀ (body : DataLang.Prog) (entered finished : State C F)
      (values : List Value), entered.clock < state.clock →
      evaluate body entered = (some (.val values), finished) →
      finished.stack = entered.stack ∧ finished.handler = entered.handler)
    (hclock : state.clock ≠ 0)
    (hval : (evaluate body
        (callEnv args size (pushEnv env handler.isSome (decClock state)))).fst =
      some (.val values))
    (hpop : popEnv (evaluate body
        (callEnv args size (pushEnv env handler.isSome (decClock state)))).snd =
      some next) :
    (setVars returns values next).stack = state.stack ∧
      (setVars returns values next).handler = state.handler := by
  simp [setVars]
  let entered := callEnv args size (pushEnv env handler.isSome (decClock state))
  have smaller : entered.clock < state.clock := by
    simp [entered, callEnv, pushEnv, decClock]
    omega
  let last := (evaluate body entered).snd
  have bodyRun : evaluate body entered = (some (.val values), last) :=
    Prod.ext hval rfl
  have control := valueControl body entered last values smaller bodyRun
  exact popEnv_call_preserves_control state last next args size env handler.isSome
    control.1 control.2 hpop

/-- A raised continuing call restores control through the installed handler;
Flapjack infrastructure for the call handler branch. -/
private theorem evaluate_call_stack_handler_raise {C F : Type}
    {state next : State C F} {args : List Value} {bodyCallee : DataLang.Prog}
    {size : Option Nat} {env : Spt Value} {value : Value} {name : Nat}
    {bodyHandler : DataLang.Prog}
    (raiseControl : ∀ (body : DataLang.Prog) (entered finished : State C F) (value : Value),
      entered.clock < state.clock →
      evaluate body entered = (some (.err (.raise value)), finished) →
      ∃ jumped, jumpExc entered = some jumped ∧ finished.stack = jumped.stack ∧
        finished.handler = jumped.handler)
    (normalControl : ∀ (body : DataLang.Prog) (entered finished : State C F),
      entered.clock < state.clock → evaluate body entered = (none, finished) →
      finished.stack = entered.stack ∧ finished.handler = entered.handler)
    (hclock : state.clock ≠ 0)
    (hval : (evaluate bodyCallee
        (callEnv args size
          (pushEnv env (some (name, bodyHandler)).isSome (decClock state)))).fst =
      some (.err (.raise value)))
    (run : evaluate bodyHandler (setVar name value
        (evaluate bodyCallee
          (callEnv args size
            (pushEnv env (some (name, bodyHandler)).isSome (decClock state)))).snd) =
      (none, next)) :
    next.stack = state.stack ∧ next.handler = state.handler := by
  let entered := callEnv args size
    (pushEnv env (some (name, bodyHandler)).isSome (decClock state))
  have smaller : entered.clock < state.clock := by
    simp [entered, callEnv, pushEnv, decClock]
    omega
  let last := (evaluate bodyCallee entered).snd
  have bodyRun : evaluate bodyCallee entered =
      (some (.err (.raise value)), last) :=
    Prod.ext hval rfl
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
  · exact evaluate_call_stack_handler_value valueControl ‹¬state.clock = 0›
      ‹(evaluate _ _).fst = some (Result.val _)›
      ‹popEnv (evaluate _ _).snd = some _›
  · exact evaluate_call_stack_handler_raise raiseControl normalControl ‹¬state.clock = 0›
      ‹(evaluate _ _).fst = some (Result.err (ErrorResult.raise _))›
      run

end Flapjack.Compiler.Backend.DataSem
