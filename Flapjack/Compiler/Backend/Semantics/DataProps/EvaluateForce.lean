module

public import Flapjack.Compiler.Backend.Semantics.DataSem.EvaluateClock
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-! Control restoration after evaluating a forced thunk. -/
namespace Flapjack.Compiler.Backend.DataSem
open Flapjack Flapjack.SemanticPrimitivesHOL

/-- A callee that returns with its entry stack and handler intact can pop the
saved caller frame to restore both fields. This is auxiliary infrastructure. -/
theorem popEnv_call_preserves_control {C F : Type} (state bodyNext next : State C F)
    (args : List Value) (size : Option Nat) (env : Spt Value) (hasHandler : Bool)
    (stack : bodyNext.stack = (callEnv args size (pushEnv env hasHandler (decClock state))).stack)
    (handler : bodyNext.handler = (callEnv args size (pushEnv env hasHandler (decClock state))).handler)
    (pop : popEnv bodyNext = some next) :
    next.stack = state.stack ∧ next.handler = state.handler := by
  cases hasHandler <;> simp [popEnv, stack, handler, callEnv, pushEnv, decClock] at pop
  all_goals subst next
  all_goals simp

/-- Jumping from a call entry with a fresh handler selects the frame just
pushed for that call. This is auxiliary infrastructure for handled calls. -/
theorem jumpExc_callEnv_push_handler {C F : Type} (state : State C F)
    (args : List Value) (size : Option Nat) (env : Spt Value) :
    jumpExc (callEnv args size (pushEnv env true (decClock state))) =
      some { (callEnv args size (pushEnv env true (decClock state))) with
        stack := state.stack, handler := state.handler, locals := env, localsSize := state.localsSize } := by
  simp [jumpExc, callEnv, pushEnv, decClock]

/-- A successful thunk-force call restores control after popping the frame;
Flapjack infrastructure for the continuing-force branch. -/
private theorem evaluate_force_stack_handler_value {C F : Type}
    {state next : State C F} {args : List Value} {body : DataLang.Prog}
    {size : Option Nat} {env : Spt Value} {dest : Nat} {value : Value}
    (bodyControl : ∀ (body : DataLang.Prog) (entered finished : State C F)
      (values : List Value), entered.clock < state.clock →
      evaluate body entered = (some (.val values), finished) →
      finished.stack = entered.stack ∧ finished.handler = entered.handler)
    (hclock : state.clock ≠ 0)
    (hfix : (fixClock (callEnv args size (pushEnv env false (decClock state)))
        (evaluate body (callEnv args size (pushEnv env false (decClock state))))).fst =
      some (.val [value]))
    (hpop : popEnv (fixClock (callEnv args size (pushEnv env false (decClock state)))
        (evaluate body (callEnv args size (pushEnv env false (decClock state))))).snd =
      some next) :
    (setVar dest value next).stack = state.stack ∧
      (setVar dest value next).handler = state.handler := by
  let entered := callEnv args size (pushEnv env false (decClock state))
  have smaller : entered.clock < state.clock := by
    simp [entered, callEnv, pushEnv, decClock]
    omega
  let last := (fixClock entered (evaluate body entered)).snd
  have bodyRun : evaluate body entered = (some (.val [value]), last) := by
    rw [← fixClockEvaluate]
    exact Prod.ext hfix rfl
  have control := bodyControl body entered last [value] smaller bodyRun
  exact popEnv_call_preserves_control state last next args size env false
    control.1 control.2 hpop

/-- A continuing force restores its caller's control state, provided that
the invoked body preserves control when it returns values. The premise is the
still-open returned-value part of the general evaluator theorem. -/
theorem evaluate_force_stack_handler {C F : Type} (ret : Option (Nat × NumSet)) (label src : Nat)
    (state next : State C F)
    (bodyControl : ∀ (body : DataLang.Prog) (entered finished : State C F) (values : List Value),
      entered.clock < state.clock → evaluate body entered = (some (.val values), finished) →
      finished.stack = entered.stack ∧ finished.handler = entered.handler)
    (run : evaluate (.force ret label src) state = (none, next)) :
    next.stack = state.stack ∧ next.handler = state.handler := by
  rw [evaluate] at run
  simp only [typeError, timeoutError] at run
  case_eqs at run
  · simp [setVar]
  · exact evaluate_force_stack_handler_value bodyControl ‹¬state.clock = 0›
      ‹(fixClock _ (evaluate _ _)).fst = some (Result.val _)›
      ‹popEnv (fixClock _ (evaluate _ _)).snd = some _›

end Flapjack.Compiler.Backend.DataSem
