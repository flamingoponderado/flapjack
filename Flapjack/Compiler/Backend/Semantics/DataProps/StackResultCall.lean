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
    all_goals
      have smaller : (decClock state).clock < state.clock := by
        simp only [decClock]
        omega
    · have hval := ‹(evaluate _ (callEnv _ _ (decClock state))).fst = some _›
      have bodyRun := Prod.ext (y := (_, _)) hval rfl
      have control := bodyIH _ _ _ _ (by exact smaller) bodyRun
      exact stackResult_transport state (callEnv _ _ (decClock state)) _ _ rfl rfl control
    · have hval := ‹(evaluate _ (callEnv _ _ (pushEnv _ _ _))).fst = some (.err (.raise _))›
      have bodyRun := Prod.ext (y := (_, _)) hval rfl
      obtain ⟨jumped, jumpRun, afterStack, afterHandler, afterLocals⟩ :=
        bodyIH _ _ _ _ (by exact smaller) bodyRun
      obtain ⟨original, originalRun, jumpedStack, jumpedHandler, jumpedLocals⟩ :=
        jumpExc_callEnv_push_noHandler_inv_locals state jumped _ _ _ jumpRun
      exact ⟨original, originalRun, afterStack.trans jumpedStack,
        afterHandler.trans jumpedHandler, afterLocals.trans jumpedLocals⟩
    · have hval := ‹(evaluate _ (callEnv _ _ (pushEnv _ _ _))).fst = some (.err (.raise _))›
      have bodyRun := Prod.ext (y := (_, _)) hval rfl
      obtain ⟨jumped, jumpRun, afterStack, afterHandler, _⟩ :=
        bodyIH _ _ _ _ (by exact smaller) bodyRun
      have jumpEq := Option.some.inj
        (jumpRun.symm.trans (jumpExc_callEnv_push_handler state _ _ _))
      subst jumpEq
      have control := bodyIH _ _ _ _
        (by exact Nat.lt_of_le_of_lt (evaluate_clock_le _ _) smaller) run
      exact stackResult_transport state _ next (some result) afterStack afterHandler control
    · have hnoraise := ‹∀ value, _ = ErrorResult.raise value → False›
      rename ErrorResult Value => errorv
      cases errorv with
      | abort reason => trivial
      | raise raised => exact (hnoraise raised rfl).elim

end Flapjack.Compiler.Backend.DataSem
