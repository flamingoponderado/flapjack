module

public import Flapjack.Compiler.Backend.Semantics.BvlProps.EvaluateCode
public import Flapjack.Compiler.Backend.Semantics.BvlProps.EvaluateEvents
public import Flapjack.Misc.ClockWeightInduction
public import Flapjack.Misc.ShiftSeq
public import Flapjack.Misc.List

@[expose] public section

/-! Oracle-shift and installed-code invariants for BVL evaluation. -/
namespace Flapjack.Compiler.Backend.BvlProps
open Flapjack.Compiler.Backend.BvlSem Flapjack.SemanticPrimitivesHOL

namespace OracleAdvanceCarrier
/-- Canonical BVL state finite-support view roundtrip. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : StateBroad C F, (State.ofBroad s).toBroad = s) ∧
      (∀ s : State C F, State.ofBroad s.toBroad = s) :=
  BvlSem.holFmapAsFiniteSupportWitness
end OracleAdvanceCarrier

/-- The code trees installed by the first `n` oracle configurations. -/
private def oracleTrees {C : Type} (oracle : CompileOracle C) (n : Nat) :
    List (Spt (Nat × Bvl.Exp)) :=
  (Flapjack.genlist oracle n).map (fun entry => sptFromAList entry.2)

/-- The oracle advances by a finite shift and the code is the left fold of the
corresponding installed code trees over the old code. -/
private def codeAdvance {C F : Type} (source next : State C F) : Prop :=
  ∃ n : Nat,
    next.compileOracle = Flapjack.holShiftSeq n source.compileOracle ∧
      next.code = (oracleTrees source.compileOracle n).foldl sptUnion source.code

private theorem genlist_add_bvl {α : Type} (f : Nat → α) (a b : Nat) :
    Flapjack.genlist f (a + b) =
      Flapjack.genlist f a ++ Flapjack.genlist (fun i => f (a + i)) b := by
  rw [Flapjack.genlist_range, Flapjack.genlist_range, Flapjack.genlist_range,
    List.range_add, List.map_append]
  simp only [List.map_map, Function.comp_def]

private theorem oracleTrees_append_shift {C : Type} (oracle : CompileOracle C)
    (a b : Nat) :
    oracleTrees oracle (a + b) =
      oracleTrees oracle a ++ oracleTrees (Flapjack.holShiftSeq a oracle) b := by
  unfold oracleTrees
  rw [genlist_add_bvl]
  have hshift : (fun i => oracle (a + i)) = Flapjack.holShiftSeq a oracle := by
    funext i
    simp [Flapjack.holShiftSeq, Nat.add_comm]
  rw [hshift, List.map_append]

private theorem codeAdvance_refl {C F : Type} (source : State C F) :
    codeAdvance source source := by
  refine ⟨0, ?_, ?_⟩
  · funext i
    simp [Flapjack.holShiftSeq]
  · simp [oracleTrees, Flapjack.genlist]

private theorem codeAdvance_congr_right {C F : Type} {source middle next : State C F}
    (advance : codeAdvance source middle) (hcode : next.code = middle.code)
    (horacle : next.compileOracle = middle.compileOracle) :
    codeAdvance source next := by
  rcases advance with ⟨n, hor, hc⟩
  exact ⟨n, horacle.trans hor, hcode.trans hc⟩

private theorem codeAdvance_same {C F : Type} (source next : State C F)
    (hcode : next.code = source.code)
    (horacle : next.compileOracle = source.compileOracle) :
    codeAdvance source next :=
  codeAdvance_congr_right (codeAdvance_refl source) hcode horacle

private theorem codeAdvance_trans {C F : Type} {source middle next : State C F}
    (first : codeAdvance source middle) (second : codeAdvance middle next) :
    codeAdvance source next := by
  rcases first with ⟨n, hor1, hcode1⟩
  rcases second with ⟨k, hor2, hcode2⟩
  refine ⟨n + k, ?_, ?_⟩
  · rw [hor2, hor1]
    funext i
    simp only [Flapjack.holShiftSeq]
    congr 1
    omega
  · rw [hcode2, hcode1, hor1]
    rw [← List.foldl_append, ← oracleTrees_append_shift]

private theorem codeAdvance_install {C F : Type} (args : List BvlSem.Value)
    (source next : State C F) (value : BvlSem.Value)
    (run : doInstall (R := BvlSem.Value) args source = .val (value, next)) :
    codeAdvance source next := by
  have h := doInstall_code args source next value run
  refine ⟨1, ?_, ?_⟩
  · rw [h.2.2]
    funext i
    simp [Flapjack.holShiftSeq]
  · rw [h.1]
    simp [oracleTrees, Flapjack.genlist]

private theorem codeAdvance_doApp {C F : Type} (op : ClosLang.Op)
    (args : List BvlSem.Value) (source next : State C F) (value : BvlSem.Value)
    (run : doApp op args source = .val (value, next)) :
    codeAdvance source next := by
  by_cases install : op = .install
  · subst install
    exact codeAdvance_install args source next value (by simpa [doApp] using run)
  · have h := doApp_code op args source next value install run
    exact codeAdvance_same source next h.1 h.2.2

private theorem codeAdvance_decClock {C F : Type} (n : Nat) (source : State C F) :
    codeAdvance source (decClock n source) :=
  codeAdvance_same source (decClock n source) rfl rfl

private theorem evaluate_raise_advance {C F : Type} (body : Bvl.Exp)
    (env : List BvlSem.Value) (source final : State C F)
    (result : Result (List BvlSem.Value) BvlSem.Value)
    (bodyIH : ∀ (last : State C F) (bodyResult : Result (List BvlSem.Value) BvlSem.Value),
      evaluate [body] env source = (bodyResult, last) → codeAdvance source last)
    (run : evaluate [.raise body] env source = (result, final)) :
    codeAdvance source final := by
  cases bodyRun : evaluate [body] env source with
  | mk bodyResult last =>
    rw [evaluate, bodyRun] at run
    have advance := bodyIH last bodyResult bodyRun
    cases bodyResult with
    | err error =>
      simp at run
      rcases run with ⟨rfl, rfl⟩
      exact advance
    | val values =>
      simp at run
      rcases run with ⟨rfl, rfl⟩
      exact advance

private theorem evaluate_let_advance {C F : Type} (bindings : List Bvl.Exp)
    (body : Bvl.Exp) (env : List BvlSem.Value) (source final : State C F)
    (result : Result (List BvlSem.Value) BvlSem.Value)
    (bindingsIH : ∀ (last : State C F)
      (bindingResult : Result (List BvlSem.Value) BvlSem.Value),
      evaluate bindings env source = (bindingResult, last) →
        codeAdvance source last)
    (bodyIH : ∀ (bodyEnv : List BvlSem.Value) (start last : State C F)
      (bodyResult : Result (List BvlSem.Value) BvlSem.Value),
      start.clock ≤ source.clock →
        evaluate [body] bodyEnv start = (bodyResult, last) →
          codeAdvance start last)
    (run : evaluate [.let bindings body] env source = (result, final)) :
    codeAdvance source final := by
  rw [evaluate, fixClock_evaluate] at run
  cases bindingsRun : evaluate bindings env source with
  | mk bindingResult last =>
    have bound : last.clock ≤ source.clock := by
      have clock := evaluate_clock_le bindings env source
      simpa [bindingsRun] using clock
    rw [bindingsRun] at run
    have advance := bindingsIH last bindingResult bindingsRun
    cases bindingResult with
    | err error =>
      simp at run
      rcases run with ⟨rfl, rfl⟩
      exact advance
    | val values =>
      dsimp only at run
      exact codeAdvance_trans advance
        (bodyIH (values ++ env) last final result bound run)

private theorem evaluate_if_advance {C F : Type} (condition yes no : Bvl.Exp)
    (env : List BvlSem.Value) (source final : State C F)
    (result : Result (List BvlSem.Value) BvlSem.Value)
    (conditionIH : ∀ (last : State C F) (testResult : Result (List BvlSem.Value) BvlSem.Value),
      evaluate [condition] env source = (testResult, last) →
        codeAdvance source last)
    (branchIH : ∀ (choice : Bool) (start last : State C F)
      (branchResult : Result (List BvlSem.Value) BvlSem.Value),
      start.clock ≤ source.clock →
        evaluate [if choice then yes else no] env start = (branchResult, last) →
          codeAdvance start last)
    (run : evaluate [.ifThenElse condition yes no] env source = (result, final)) :
    codeAdvance source final := by
  rw [evaluate, fixClock_evaluate] at run
  cases conditionRun : evaluate [condition] env source with
  | mk testResult last =>
    have bound : last.clock ≤ source.clock := by
      have clock := evaluate_clock_le [condition] env source
      simpa [conditionRun] using clock
    rw [conditionRun] at run
    have advance := conditionIH last testResult conditionRun
    cases testResult with
    | err error =>
      simp at run
      rcases run with ⟨rfl, rfl⟩
      exact advance
    | val values =>
      obtain ⟨value, rfl⟩ :=
        evaluate_singleton condition env source last values conditionRun
      dsimp only at run
      cases boolRun : asBool value with
      | none =>
        simp [boolRun] at run
        rcases run with ⟨rfl, rfl⟩
        exact advance
      | some choice =>
        cases choice
        · simp [boolRun] at run
          exact codeAdvance_trans advance
            (branchIH false last final result bound run)
        · simp [boolRun] at run
          exact codeAdvance_trans advance
            (branchIH true last final result bound run)

private theorem evaluate_handle_advance {C F : Type} (body handler : Bvl.Exp)
    (env : List BvlSem.Value) (source final : State C F)
    (result : Result (List BvlSem.Value) BvlSem.Value)
    (bodyIH : ∀ (last : State C F) (bodyResult : Result (List BvlSem.Value) BvlSem.Value),
      evaluate [body] env source = (bodyResult, last) → codeAdvance source last)
    (handlerIH : ∀ (value : BvlSem.Value) (start last : State C F)
      (handlerResult : Result (List BvlSem.Value) BvlSem.Value),
      start.clock ≤ source.clock →
        evaluate [handler] (value :: env) start = (handlerResult, last) →
          codeAdvance start last)
    (run : evaluate [.handle body handler] env source = (result, final)) :
    codeAdvance source final := by
  rw [evaluate, fixClock_evaluate] at run
  cases bodyRun : evaluate [body] env source with
  | mk bodyResult last =>
    have bound : last.clock ≤ source.clock := by
      have clock := evaluate_clock_le [body] env source
      simpa [bodyRun] using clock
    rw [bodyRun] at run
    have advance := bodyIH last bodyResult bodyRun
    cases bodyResult with
    | val values =>
      simp at run
      rcases run with ⟨rfl, rfl⟩
      exact advance
    | err error =>
      cases error with
      | abort reason =>
        simp at run
        rcases run with ⟨rfl, rfl⟩
        exact advance
      | raise value =>
        dsimp only at run
        exact codeAdvance_trans advance
          (handlerIH value last final result bound run)

private theorem evaluate_tick_advance {C F : Type} (body : Bvl.Exp)
    (env : List BvlSem.Value) (source final : State C F)
    (result : Result (List BvlSem.Value) BvlSem.Value)
    (bodyIH : ∀ (start last : State C F)
      (bodyResult : Result (List BvlSem.Value) BvlSem.Value),
      start.clock < source.clock →
        evaluate [body] env start = (bodyResult, last) → codeAdvance start last)
    (run : evaluate [.tick body] env source = (result, final)) :
    codeAdvance source final := by
  rw [evaluate] at run
  split at run
  · simp at run
    rcases run with ⟨rfl, rfl⟩
    exact codeAdvance_refl source
  · have smaller : (decClock 1 source).clock < source.clock := by
      simp [decClock]
      omega
    have advance := bodyIH (decClock 1 source) final result smaller run
    exact codeAdvance_trans (codeAdvance_decClock 1 source) advance

private theorem evaluate_cons_advance {C F : Type} (first second : Bvl.Exp)
    (tail : List Bvl.Exp) (env : List BvlSem.Value) (source final : State C F)
    (result : Result (List BvlSem.Value) BvlSem.Value)
    (headIH : ∀ (last : State C F) (headResult : Result (List BvlSem.Value) BvlSem.Value),
      evaluate [first] env source = (headResult, last) → codeAdvance source last)
    (tailIH : ∀ (start last : State C F)
      (tailResult : Result (List BvlSem.Value) BvlSem.Value),
      start.clock ≤ source.clock →
        evaluate (second :: tail) env start = (tailResult, last) →
          codeAdvance start last)
    (run : evaluate (first :: second :: tail) env source = (result, final)) :
    codeAdvance source final := by
  cases headRun : evaluate [first] env source with
  | mk headResult last =>
    have advance := headIH last headResult headRun
    have bound : last.clock ≤ source.clock := by
      have clock := evaluate_clock_le [first] env source
      simpa [headRun] using clock
    rw [evaluate, fixClock_evaluate, headRun] at run
    dsimp only at run
    cases headResult with
    | err error =>
      simp at run
      rcases run with ⟨rfl, rfl⟩
      exact advance
    | val values =>
      cases tailRun : evaluate (second :: tail) env last with
      | mk tailResult tailFinal =>
        rw [tailRun] at run
        have tailAdvance :=
          tailIH last tailFinal tailResult bound tailRun
        cases tailResult with
        | err error =>
          simp at run
          rcases run with ⟨rfl, rfl⟩
          exact codeAdvance_trans advance tailAdvance
        | val tail =>
          simp at run
          rcases run with ⟨rfl, rfl⟩
          exact codeAdvance_trans advance tailAdvance

private theorem evaluate_op_advance {C F : Type} (op : ClosLang.Op)
    (args : List Bvl.Exp) (env : List BvlSem.Value) (source final : State C F)
    (result : Result (List BvlSem.Value) BvlSem.Value)
    (argsIH : ∀ (last : State C F) (argResult : Result (List BvlSem.Value) BvlSem.Value),
      evaluate args env source = (argResult, last) → codeAdvance source last)
    (run : evaluate [.op op args] env source = (result, final)) :
    codeAdvance source final := by
  rw [evaluate, fixClock_evaluate] at run
  cases argsRun : evaluate args env source with
  | mk argResult last =>
    rw [argsRun] at run
    have advance := argsIH last argResult argsRun
    cases argResult with
    | err error =>
      simp at run
      rcases run with ⟨rfl, rfl⟩
      exact advance
    | val arguments =>
      cases appRun : doApp op arguments.reverse last with
      | err error =>
        simp [appRun] at run
        rcases run with ⟨rfl, rfl⟩
        exact advance
      | val pair =>
        rcases pair with ⟨value, next⟩
        simp [appRun] at run
        rcases run with ⟨rfl, rfl⟩
        exact codeAdvance_trans advance
          (codeAdvance_doApp op arguments.reverse last next value appRun)

private theorem evaluate_force_advance {C F : Type} (location index : Nat)
    (env : List BvlSem.Value) (source final : State C F)
    (result : Result (List BvlSem.Value) BvlSem.Value)
    (bodyIH : ∀ (body : Bvl.Exp) (bodyEnv : List BvlSem.Value)
      (start last : State C F) (bodyResult : Result (List BvlSem.Value) BvlSem.Value),
      start.clock < source.clock →
        evaluate [body] bodyEnv start = (bodyResult, last) →
          codeAdvance start last)
    (run : evaluate [.force location index] env source = (result, final)) :
    codeAdvance source final := by
  rw [evaluate] at run
  split at run
  · simp at run
    rcases run with ⟨rfl, rfl⟩
    exact codeAdvance_refl source
  · split at run
    · simp at run
      rcases run with ⟨rfl, rfl⟩
      exact codeAdvance_refl source
    · simp at run
      rcases run with ⟨rfl, rfl⟩
      exact codeAdvance_refl source
    · simp at run
      rcases run with ⟨rfl, rfl⟩
      exact codeAdvance_refl source
    · split at run
      · simp at run
        rcases run with ⟨rfl, rfl⟩
        exact codeAdvance_refl source
      · rename_i args body found
        split at run
        · simp at run
          rcases run with ⟨rfl, rfl⟩
          exact codeAdvance_refl source
        · have smaller : (decClock 1 source).clock < source.clock := by
            simp [decClock]
            omega
          have advance :=
            bodyIH body args (decClock 1 source) final result smaller run
          exact codeAdvance_trans (codeAdvance_decClock 1 source) advance

private theorem evaluate_call_advance {C F : Type} (ticks : Nat)
    (location : Option Nat) (args : List Bvl.Exp) (env : List BvlSem.Value)
    (source final : State C F) (result : Result (List BvlSem.Value) BvlSem.Value)
    (argsIH : ∀ (last : State C F) (argResult : Result (List BvlSem.Value) BvlSem.Value),
      evaluate args env source = (argResult, last) → codeAdvance source last)
    (bodyIH : ∀ (body : Bvl.Exp) (bodyEnv : List BvlSem.Value) (start last : State C F)
      (bodyResult : Result (List BvlSem.Value) BvlSem.Value), start.clock < source.clock →
        evaluate [body] bodyEnv start = (bodyResult, last) →
          codeAdvance start last)
    (run : evaluate [.call ticks location args] env source = (result, final)) :
    codeAdvance source final := by
  rw [evaluate, fixClock_evaluate] at run
  cases argsRun : evaluate args env source with
  | mk argResult last =>
    have bound : last.clock ≤ source.clock := by
      have clock := evaluate_clock_le args env source
      simpa [argsRun] using clock
    rw [argsRun] at run
    have advance := argsIH last argResult argsRun
    cases argResult with
    | err error =>
      simp at run
      rcases run with ⟨rfl, rfl⟩
      exact advance
    | val arguments =>
      dsimp only at run
      cases found : findCode location arguments last.code with
      | none =>
        simp [found] at run
        rcases run with ⟨rfl, rfl⟩
        exact advance
      | some entry =>
        rcases entry with ⟨bodyEnv, body⟩
        rw [found] at run
        dsimp only at run
        split at run
        · simp at run
          rcases run with ⟨rfl, rfl⟩
          exact advance
        · have smaller : (decClock (ticks + 1) last).clock < source.clock := by
            simp [decClock]
            omega
          have bodyAdvance :=
            bodyIH body bodyEnv (decClock (ticks + 1) last) final result
              smaller run
          exact codeAdvance_trans advance
            (codeAdvance_trans (codeAdvance_decClock (ticks + 1) last)
              bodyAdvance)

private theorem evaluate_code_advance_prefix {C F : Type} (expressions : List Bvl.Exp)
    (env : List BvlSem.Value) (source final : State C F)
    (result : Result (List BvlSem.Value) BvlSem.Value)
    (run : evaluate expressions env source = (result, final)) :
    codeAdvance source final := by
  refine clockWeightInduction (α := List Bvl.Exp) (σ := State C F) (·.clock)
    expsWeight
    (motive := fun expressions source => ∀ env final result,
      evaluate expressions env source = (result, final) →
        codeAdvance source final) ?_
    expressions source env final result run
  intro expressions source exprIH₀ smaller₀
  have exprIH := fun (es : List Bvl.Exp) (env' : List BvlSem.Value)
      (s final : State C F) (result : Result (List BvlSem.Value) BvlSem.Value) h1 h2 run =>
    exprIH₀ es s h1 h2 env' final result run
  have smaller := fun (es : List Bvl.Exp) (env' : List BvlSem.Value)
      (s final : State C F) (result : Result (List BvlSem.Value) BvlSem.Value) h1 run =>
    smaller₀ es s h1 env' final result run
  intro env final result run
  cases expressions with
  | nil =>
    simp [evaluate] at run
    rcases run with ⟨rfl, rfl⟩
    exact codeAdvance_refl source
  | cons first rest =>
    cases rest with
    | cons second tail =>
      apply evaluate_cons_advance first second tail env source final result ?_ ?_ run
      · intro last headResult headRun
        apply exprIH [first] env source last headResult (by omega) ?_ headRun
        simp only [expsWeight] at ⊢
        have := expWeight_pos second
        omega
      · intro start last tailResult bound tailRun
        apply exprIH (second :: tail) env start last tailResult (by omega) ?_ tailRun
        simp only [expsWeight] at ⊢
        omega
    | nil =>
      cases first with
      | var index =>
        rw [evaluate] at run
        split at run
        · simp at run
          rcases run with ⟨rfl, rfl⟩
          exact codeAdvance_refl source
        · simp at run
          rcases run with ⟨rfl, rfl⟩
          exact codeAdvance_refl source
      | raise body =>
        apply evaluate_raise_advance body env source final result ?_ run
        intro last bodyResult bodyRun
        apply exprIH [body] env source last bodyResult (by omega) ?_ bodyRun
        simp only [expsWeight, expWeight] at ⊢
        omega
      | tick body =>
        apply evaluate_tick_advance body env source final result ?_ run
        intro start last bodyResult bound bodyRun
        exact smaller [body] env start last bodyResult (by omega) bodyRun
      | «let» bindings body =>
        apply evaluate_let_advance bindings body env source final result ?_ ?_ run
        · intro last bindingResult bindingRun
          apply exprIH bindings env source last bindingResult (by omega) ?_ bindingRun
          simp only [expsWeight, expWeight] at ⊢
          omega
        · intro bodyEnv start last bodyResult bound bodyRun
          apply exprIH [body] bodyEnv start last bodyResult (by omega) ?_ bodyRun
          simp only [expsWeight, expWeight] at ⊢
          omega
      | handle body handler =>
        apply evaluate_handle_advance body handler env source final result ?_ ?_ run
        · intro last bodyResult bodyRun
          apply exprIH [body] env source last bodyResult (by omega) ?_ bodyRun
          simp only [expsWeight, expWeight] at ⊢
          omega
        · intro value start last handlerResult bound handlerRun
          apply exprIH [handler] (value :: env) start last handlerResult (by omega) ?_
            handlerRun
          simp only [expsWeight, expWeight] at ⊢
          omega
      | ifThenElse condition yes no =>
        apply evaluate_if_advance condition yes no env source final result ?_ ?_ run
        · intro last testResult testRun
          apply exprIH [condition] env source last testResult (by omega) ?_ testRun
          simp only [expsWeight, expWeight] at ⊢
          omega
        · intro choice start last branchResult bound branchRun
          apply exprIH [if choice then yes else no] env start last branchResult
            (by omega) ?_ branchRun
          cases choice
          · simp only [Bool.false_eq_true, ↓reduceIte, expsWeight, expWeight] at ⊢
            omega
          · simp only [↓reduceIte, expsWeight, expWeight] at ⊢
            omega
      | op op args =>
        apply evaluate_op_advance op args env source final result ?_ run
        intro last argResult argRun
        apply exprIH args env source last argResult (by omega) ?_ argRun
        simp only [expsWeight, expWeight] at ⊢
        omega
      | call ticks location args =>
        apply evaluate_call_advance ticks location args env source final result ?_ ?_ run
        · intro last argResult argRun
          apply exprIH args env source last argResult (by omega) ?_ argRun
          simp only [expsWeight, expWeight] at ⊢
          omega
        · intro body bodyEnv start last bodyResult bound bodyRun
          exact smaller [body] bodyEnv start last bodyResult (by omega) bodyRun
      | force location index =>
        apply evaluate_force_advance location index env source final result ?_ run
        intro body bodyEnv start last bodyResult bound bodyRun
        exact smaller [body] bodyEnv start last bodyResult (by omega) bodyRun

/-- HOL `evaluate_code`: evaluation advances the compiler oracle by a finite
shift and installs exactly the oracle's code trees by left fold of `union`.
Length note: HOL is 79 lines (297-375), Lean is 16 lines plus 524 lines of
new oracle-advance helpers (540 total, about 6.8x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/semantics/bvlPropsScript.sml" "evaluate_code"
  (fmap_as_finite_support := [refs])]
theorem evaluateCode {C F : Type} (xs : List Bvl.Exp) (env : List BvlSem.Value)
    (source : Flapjack.Compiler.Backend.BvlSem.State C F)
    (vs : Result (List BvlSem.Value) BvlSem.Value)
    (next : Flapjack.Compiler.Backend.BvlSem.State C F)
    (run : evaluate xs env source = (vs, next)) :
    ∃ n : Nat,
      next.compileOracle = Flapjack.holShiftSeq n source.compileOracle ∧
        next.code = ((Flapjack.genlist source.compileOracle n).map
          (fun entry => sptFromAList entry.2)).foldl sptUnion source.code :=
  evaluate_code_advance_prefix xs env source next vs run

end Flapjack.Compiler.Backend.BvlProps
