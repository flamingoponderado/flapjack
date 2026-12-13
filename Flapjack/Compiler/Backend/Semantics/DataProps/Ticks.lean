module

public import Flapjack.Compiler.Backend.Semantics.DataSem.EvaluateClock
public import Lean.Elab.Tactic.Omega
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-! Execution of compiler-generated tick sequences. -/
namespace Flapjack.Compiler.Backend.DataSem
open Flapjack Flapjack.SemanticPrimitivesHOL

/-- A generated tick sequence either consumes its requested clock budget or
times out with cleared locals and stack. The original theorem also uses the
iterated decrement operation; this equivalent subtraction form is untagged
pending evaluator and carrier correspondence review. -/
theorem evaluate_mkTicks {C F : Type} (program : DataLang.Prog) (state : State C F) (ticks : Nat) :
    evaluate (DataLang.mkTicks ticks program) state =
      if state.clock < ticks then
        (some (.err (.abort .timeoutError)),
          { state with clock := 0, locals := .ln, stack := [], localsSize := some 0 })
      else evaluate program { state with clock := state.clock - ticks } := by
  induction ticks generalizing state with
  | zero => simp [DataLang.mkTicks]
  | succ ticks ih =>
    rw [DataLang.mkTicks, evaluate, fixClockEvaluate]
    by_cases zero : state.clock = 0
    · simp [evaluate, zero, flushState]
    · simp only [evaluate, zero, ↓reduceIte]
      rw [ih]
      simp only [decClock]
      by_cases enough : state.clock < ticks + 1
      · have small : state.clock - 1 < ticks := by omega
        simp [enough, small]
      · have enough' : ¬ state.clock - 1 < ticks := by omega
        simp [enough, enough', show state.clock - 1 - ticks = state.clock - (ticks + 1) by omega]

/-- Original `funpow_dec_clock_clock`
(`cakeml/compiler/backend/semantics/dataPropsScript.sml`): iterating the data
evaluator's clock decrement subtracts the iteration count from the clock and
leaves every other state field unchanged. -/
@[hol "cakeml/compiler/backend/semantics/dataPropsScript.sml" "funpow_dec_clock_clock"]
theorem funpow_decClock_clock {C F : Type} (n : Nat) (s : State C F) :
    Nat.iterate decClock n s = { s with clock := s.clock - n } := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, decClock]
    congr 1
    dsimp only
    omega

/-- Original `evaluate_mk_ticks`
(`cakeml/compiler/backend/semantics/dataPropsScript.sml`): a generated tick
sequence either consumes its requested clock budget or times out with cleared
locals and stack. HOL states the non-timeout branch at
`FUNPOW dec_clock n s`, which `funpow_decClock_clock` rewrites to the
subtraction form used by `evaluate_mkTicks`. -/
@[hol "cakeml/compiler/backend/semantics/dataPropsScript.sml" "evaluate_mk_ticks"]
theorem evaluate_mkTicksHOL {C F : Type} (program : DataLang.Prog) (state : State C F)
    (ticks : Nat) :
    evaluate (DataLang.mkTicks ticks program) state =
      if state.clock < ticks then
        (some (.err (.abort .timeoutError)),
          { state with clock := 0, locals := .ln, stack := [], localsSize := some 0 })
      else evaluate program (Nat.iterate decClock ticks state) := by
  rw [evaluate_mkTicks, funpow_decClock_clock]

end Flapjack.Compiler.Backend.DataSem
