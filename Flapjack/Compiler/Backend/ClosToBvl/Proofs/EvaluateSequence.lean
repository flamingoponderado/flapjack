module

public import Flapjack.Compiler.Backend.ClosToBvl.Proofs.EvaluatePost
public import Flapjack.Compiler.Backend.Semantics.ClosProps.InstallConst
public import Flapjack.Compiler.Backend.Semantics.ClosSem.EvaluateLength
public import Flapjack.Compiler.Backend.Semantics.BvlSem.EvaluateLength

@[expose] public section

/-! Sequential composition for the closure-to-BVL simulation candidate. -/
namespace Flapjack.Compiler.Backend.ClosToBvl
open Flapjack.SemanticPrimitivesHOL Flapjack.SemanticPrimitivesProps

/-- Proof-side helper: any `evaluate` step keeps the source state's `maxApp`.
    No separately named HOL original; it is `ClosProps.evaluate_const` applied
    to the evaluation equation. -/
theorem maxApp_of_evaluate_const {C F : Type} {expressions : List ClosLang.Exp}
    {sourceEnv : List ClosSem.Value} {s sMiddle : ClosSem.State C F}
    {result : Result (List ClosSem.Value) ClosSem.Value}
    (run : ClosSem.evaluate expressions sourceEnv s = (result, sMiddle)) :
    sMiddle.maxApp = s.maxApp := by
  have h := (ClosProps.evaluate_const (C := C) (F := F)).1 expressions sourceEnv s
  rw [run] at h
  exact h

/-- Compose a successful singleton simulation with the simulation of a
nonempty tail. The continuation is the tail induction hypothesis; it receives
the state and environment relations established by the head. This is
Flapjack-specific infrastructure until the evaluator and carrier review is
complete. -/
theorem evaluatePost_cons_success {C F : Type}
    (s sMiddle sFinal : ClosSem.State C F) (t : BvlSem.State C F)
    (sourceEnv : List ClosSem.Value) (targetEnv : List BvlSem.Value)
    (f : HolFiniteMapExact Nat Nat) (sourceHead : ClosLang.Exp) (targetHead : Bvl.Exp)
    (sourceValue : ClosSem.Value) (tailResult : Result (List ClosSem.Value) ClosSem.Value)
    (targetTail : List Bvl.Exp) (tailNonempty : targetTail ≠ [])
    (headRun : ClosSem.evaluate [sourceHead] sourceEnv s = (.val [sourceValue], sMiddle))
    (envRelated : envRel s.maxApp f t.refs t.code sourceEnv targetEnv)
    (headPost : evaluatePost s sMiddle t targetEnv f (.val [sourceValue]) [targetHead])
    (tailIH : ∀ (tMiddle : BvlSem.State C F) (fMiddle : HolFiniteMapExact Nat Nat),
      stateRel fMiddle sMiddle tMiddle →
      envRel sMiddle.maxApp fMiddle tMiddle.refs tMiddle.code sourceEnv targetEnv →
      codeAnnotations sMiddle → sptSubspt t.code tMiddle.code →
      evaluatePost sMiddle sFinal tMiddle targetEnv fMiddle tailResult targetTail) :
    evaluatePost s sFinal t targetEnv f
      (match tailResult with | .val values => .val (sourceValue :: values) | .err error => .err error)
      (targetHead :: targetTail) := by
  have maxApp := maxApp_of_evaluate_const headRun
  obtain ⟨clock1, result1, tMiddle, fMiddle, targetRun1, related1, state1, map1, refs1,
    annotations1, clocks1, code1, env1⟩ :=
      evaluatePost_environment s sMiddle t sourceEnv targetEnv f (.val [sourceValue]) [targetHead]
        envRelated headPost
  cases result1 with
  | err error => simp [resultRel] at related1
  | val values1 =>
    cases related1 with
    | @cons a targetValue sourceTail targetTailValues valueRel restRel =>
      cases restRel
      have envMiddle : envRel sMiddle.maxApp fMiddle tMiddle.refs tMiddle.code sourceEnv targetEnv := by
        simpa [maxApp] using env1
      obtain ⟨clock2, result2, tFinal, fFinal, targetRun2, related2, state2, map2, refs2,
        annotations2, clocks2⟩ := tailIH tMiddle fMiddle state1 envMiddle annotations1 code1
      have shifted := BvlProps.evaluate_addClock [targetHead] targetEnv
        { t with clock := s.clock + clock1 } tMiddle (.val [targetValue]) clock2 targetRun1 (by simp)
      have runHead : BvlSem.evaluate [targetHead] targetEnv
          { t with clock := s.clock + (clock1 + clock2) } =
          (.val [targetValue], { tMiddle with clock := sMiddle.clock + clock2 }) := by
        simpa [Nat.add_assoc, clocks1] using shifted
      have runTail : BvlSem.evaluate targetTail targetEnv
          { tMiddle with clock := sMiddle.clock + clock2 } = (result2, tFinal) := targetRun2
      have growth : sptSubspt tMiddle.code tFinal.code := by
        exact BvlProps.evaluateMono targetTail targetEnv
          { tMiddle with clock := sMiddle.clock + clock2 } result2 tFinal targetRun2
      have finalHead := vRel_grow valueRel map2 refs2 growth
      have targetSequence : BvlSem.evaluate (targetHead :: targetTail) targetEnv
          { t with clock := s.clock + (clock1 + clock2) } =
          (match result2 with | .val values => .val (targetValue :: values) | .err error => .err error, tFinal) := by
        cases targetTail with
        | nil => contradiction
        | cons targetSecond targetRest =>
          rw [BvlSem.evaluate, BvlSem.fixClock_evaluate, runHead]
          cases result2 with
          | err error =>
            simp only at *
            rw [runTail]
          | val values =>
            simp only at *
            rw [runTail]
            rfl
      refine ⟨clock1 + clock2, _, tFinal, fFinal, targetSequence, ?_, state2,
        HolFiniteMapExact.submap_trans map1 map2, unmappedRefsSubmap_trans refs1 refs2,
        annotations2, clocks2⟩
      cases tailResult with
      | err error =>
        cases result2 with
        | val values => simp [resultRel] at related2
        | err targetError => simpa [resultRel, maxApp] using related2
      | val values =>
        cases result2 with
        | err error => simp [resultRel] at related2
        | val targetValues =>
          simp only [resultRel] at related2 ⊢
          exact .cons finalHead (by simpa [maxApp] using related2)

/-- If the head raises or aborts, evaluating a nonempty list stops at that
head and retains its simulation postcondition. -/
theorem evaluatePost_cons_error {C F : Type}
    (s sFinal : ClosSem.State C F) (t : BvlSem.State C F)
    (targetEnv : List BvlSem.Value) (f : HolFiniteMapExact Nat Nat)
    (targetHead : Bvl.Exp) (targetTail : List Bvl.Exp) (tailNonempty : targetTail ≠ [])
    (error : ErrorResult ClosSem.Value)
    (headPost : evaluatePost s sFinal t targetEnv f (.err error) [targetHead]) :
    evaluatePost s sFinal t targetEnv f (.err error) (targetHead :: targetTail) := by
  obtain ⟨clock, targetResult, tFinal, fFinal, run, related, states, map, refs,
    annotations, clocks⟩ := headPost
  cases targetResult with
  | val values => simp [resultRel] at related
  | err targetError =>
    refine ⟨clock, .err targetError, tFinal, fFinal, ?_, related, states, map, refs, annotations, clocks⟩
    cases targetTail with
    | nil => contradiction
    | cons second rest =>
      rw [BvlSem.evaluate, BvlSem.fixClock_evaluate, run]

/-- The expression-side simulation statement for a fixed source expression
list. It records the hypotheses of the source theorem while the underlying
semantic carriers await correspondence review. -/
def expressionSimulation {C F : Type} (expressions : List ClosLang.Exp) : Prop :=
  ∀ (s sFinal : ClosSem.State C F) (t : BvlSem.State C F)
    (sourceEnv : List ClosSem.Value) (targetEnv : List BvlSem.Value)
    (f : HolFiniteMapExact Nat Nat) (aux finalAux : List (Nat × Nat × Bvl.Exp))
    (compiled : List Bvl.Exp) (result : Result (List ClosSem.Value) ClosSem.Value),
    ClosSem.evaluate expressions sourceEnv s = (result, sFinal) →
    result ≠ .err (.abort .typeError) →
    compileExpsHOL s.maxApp expressions aux = (compiled, finalAux) →
    ClosProps.everyFnLocationSome expressions → codeAnnotations s →
    ClosProps.everyFnVarsSome expressions → codeInstalled finalAux t.code →
    envRel s.maxApp f t.refs t.code sourceEnv targetEnv → stateRel f s t →
    evaluatePost s sFinal t targetEnv f result compiled

/-- Expression simulation restricted to source states below a clock bound.
This Flapjack induction interface is untagged while the source and target
semantic carriers await correspondence review. -/
def expressionSimulationBelow {C F : Type} (clockBound : Nat) (expressions : List ClosLang.Exp) : Prop :=
  ∀ (s sFinal : ClosSem.State C F) (t : BvlSem.State C F)
    (sourceEnv : List ClosSem.Value) (targetEnv : List BvlSem.Value)
    (f : HolFiniteMapExact Nat Nat) (aux finalAux : List (Nat × Nat × Bvl.Exp))
    (compiled : List Bvl.Exp) (result : Result (List ClosSem.Value) ClosSem.Value),
    s.clock < clockBound → ClosSem.evaluate expressions sourceEnv s = (result, sFinal) →
    result ≠ .err (.abort .typeError) →
    compileExpsHOL s.maxApp expressions aux = (compiled, finalAux) →
    ClosProps.everyFnLocationSome expressions → codeAnnotations s →
    ClosProps.everyFnVarsSome expressions → codeInstalled finalAux t.code →
    envRel s.maxApp f t.refs t.code sourceEnv targetEnv → stateRel f s t →
    evaluatePost s sFinal t targetEnv f result compiled

/-- A simulation valid without a clock restriction is valid below any bound. -/
theorem expressionSimulation_below {C F : Type} (clockBound : Nat) (expressions : List ClosLang.Exp)
    (simulation : expressionSimulation (C := C) (F := F) expressions) :
    expressionSimulationBelow (C := C) (F := F) clockBound expressions := by
  intro s sFinal t sourceEnv targetEnv f aux finalAux compiled result _
  exact simulation s sFinal t sourceEnv targetEnv f aux finalAux compiled result

/-- The empty expression list satisfies the source-shaped simulation. -/
theorem expressionSimulation_nil {C F : Type} : expressionSimulation (C := C) (F := F) [] := by
  intro s sFinal t sourceEnv targetEnv f aux finalAux compiled result run noTypeError compile
    locations annotations varsAnnotated installed envRelated states
  exact evaluate_nil f s sFinal t sourceEnv targetEnv aux finalAux compiled result run noTypeError
    compile locations annotations varsAnnotated installed envRelated states

/-- A variable satisfies the source-shaped simulation. -/
theorem expressionSimulation_var {C F : Type} (trace : BackendCommon.Tra) (index : Nat) :
    expressionSimulation (C := C) (F := F) [.var trace index] := by
  intro s sFinal t sourceEnv targetEnv f aux finalAux compiled result run noTypeError compile
    locations annotations varsAnnotated installed envRelated states
  exact evaluate_var_post f s sFinal t sourceEnv targetEnv trace index aux finalAux compiled result run
    noTypeError compile locations annotations varsAnnotated installed envRelated states

/-- Sequential composition exposing the source clock bound to the tail. -/
theorem evaluate_cons_post_clock {C F : Type}
    (s sFinal : ClosSem.State C F) (t : BvlSem.State C F)
    (sourceEnv : List ClosSem.Value) (targetEnv : List BvlSem.Value)
    (f : HolFiniteMapExact Nat Nat) (first second : ClosLang.Exp) (rest : List ClosLang.Exp)
    (targetHead : Bvl.Exp) (targetTail : List Bvl.Exp) (tailNonempty : targetTail ≠ [])
    (result : Result (List ClosSem.Value) ClosSem.Value)
    (run : ClosSem.evaluate (first :: second :: rest) sourceEnv s = (result, sFinal))
    (noTypeError : result ≠ .err (.abort .typeError))
    (envRelated : envRel s.maxApp f t.refs t.code sourceEnv targetEnv)
    (headIH : ∀ (headResult : Result (List ClosSem.Value) ClosSem.Value) (sMiddle : ClosSem.State C F),
      ClosSem.evaluate [first] sourceEnv s = (headResult, sMiddle) →
      headResult ≠ .err (.abort .typeError) →
      evaluatePost s sMiddle t targetEnv f headResult [targetHead])
    (tailIH : ∀ (sMiddle sLast : ClosSem.State C F) (tailResult : Result (List ClosSem.Value) ClosSem.Value)
      (tMiddle : BvlSem.State C F) (fMiddle : HolFiniteMapExact Nat Nat),
      ClosSem.evaluate (second :: rest) sourceEnv sMiddle = (tailResult, sLast) →
      tailResult ≠ .err (.abort .typeError) → stateRel fMiddle sMiddle tMiddle →
      envRel sMiddle.maxApp fMiddle tMiddle.refs tMiddle.code sourceEnv targetEnv →
      codeAnnotations sMiddle → sptSubspt t.code tMiddle.code → sMiddle.maxApp = s.maxApp →
      sMiddle.clock ≤ s.clock →
      evaluatePost sMiddle sLast tMiddle targetEnv fMiddle tailResult targetTail) :
    evaluatePost s sFinal t targetEnv f result (targetHead :: targetTail) := by
  rw [ClosSem.evaluate, ClosSem.fixClock_evaluate] at run
  cases headRun : ClosSem.evaluate [first] sourceEnv s with
  | mk headResult sMiddle =>
    rw [headRun] at run
    cases headResult with
    | err error =>
      simp only at run
      cases run
      exact evaluatePost_cons_error s sFinal t targetEnv f targetHead targetTail tailNonempty error
        (headIH (.err error) sFinal headRun noTypeError)
    | val values =>
      obtain ⟨value, rfl⟩ := ClosSem.evaluate_singleton_value first sourceEnv s sMiddle values headRun
      cases tailRun : ClosSem.evaluate (second :: rest) sourceEnv sMiddle with
      | mk tailResult sLast =>
        simp only at run
        rw [tailRun] at run
        cases tailResult with
        | val tailValues =>
          simp at run
          rcases run with ⟨rfl, rfl⟩
          apply evaluatePost_cons_success s sMiddle sLast t sourceEnv targetEnv f first targetHead
            value (.val tailValues) targetTail tailNonempty headRun envRelated (headIH _ _ headRun (by simp))
          intro tMiddle fMiddle state env annotations growth
          have maxApp := maxApp_of_evaluate_const headRun
          have clock := ClosSem.evaluate_clock_le [first] sourceEnv s
          rw [headRun] at clock
          exact tailIH sMiddle sLast (.val tailValues) tMiddle fMiddle tailRun (by simp) state env annotations growth maxApp (by simpa using clock)
        | err error =>
          simp at run
          rcases run with ⟨rfl, rfl⟩
          apply evaluatePost_cons_success s sMiddle sLast t sourceEnv targetEnv f first targetHead
            value (.err error) targetTail tailNonempty headRun envRelated (headIH _ _ headRun (by simp))
          intro tMiddle fMiddle state env annotations growth
          have maxApp := maxApp_of_evaluate_const headRun
          have clock := ClosSem.evaluate_clock_le [first] sourceEnv s
          rw [headRun] at clock
          exact tailIH sMiddle sLast (.err error) tMiddle fMiddle tailRun noTypeError state env annotations growth maxApp (by simpa using clock)

/-- Bounded simulation of a nonempty expression list from bounded head and
tail simulations. -/
theorem expressionSimulationBelow_cons {C F : Type} (clockBound : Nat) (first second : ClosLang.Exp)
    (rest : List ClosLang.Exp)
    (headIH : expressionSimulationBelow (C := C) (F := F) clockBound [first])
    (tailIH : expressionSimulationBelow (C := C) (F := F) clockBound (second :: rest)) :
    expressionSimulationBelow (C := C) (F := F) clockBound (first :: second :: rest) := by
  intro s sFinal t sourceEnv targetEnv f aux finalAux compiled result clockBounded run noTypeError compile
    locations annotations varsAnnotated installed envRelated states
  cases headCompile : compileExpHOL s.maxApp first aux with
  | mk targetHead auxMiddle =>
    have headCompiled : compileExpsHOL s.maxApp [first] aux = ([targetHead], auxMiddle) := by
      rw [compileExps_eq_list]
      simp [compileExpListHOL, headCompile]
    cases tailCompile : compileExpsHOL s.maxApp (second :: rest) auxMiddle with
    | mk targetTail auxLast =>
      have compiledEq : compileExpsHOL s.maxApp (first :: second :: rest) aux =
          (targetHead :: targetTail, auxLast) := by
        simp [compileExpsHOL, compileExpsSingleton_eq, headCompile, tailCompile]
      have equal := compile.symm.trans compiledEq
      cases equal
      have tailNonempty : targetTail ≠ [] := by
        have length := compileExps_length s.maxApp (second :: rest) auxMiddle targetTail finalAux tailCompile
        intro empty
        simp [empty] at length
      have headInstalled : codeInstalled auxMiddle t.code :=
        compileExps_codeInstalled s.maxApp (second :: rest) auxMiddle finalAux targetTail t.code tailCompile installed
      simp only [ClosProps.everyFnLocationSome] at locations
      simp only [ClosProps.everyFnVarsSome] at varsAnnotated
      have headLocations : ClosProps.everyFnLocationSome [first] := by
        simpa [ClosProps.everyFnLocationSome] using locations.1
      have tailLocations : ClosProps.everyFnLocationSome (second :: rest) := by
        simpa [ClosProps.everyFnLocationSome] using locations.2
      have headVars : ClosProps.everyFnVarsSome [first] := by
        simpa [ClosProps.everyFnVarsSome] using varsAnnotated.1
      have tailVars : ClosProps.everyFnVarsSome (second :: rest) := by
        simpa [ClosProps.everyFnVarsSome] using varsAnnotated.2
      apply evaluate_cons_post_clock s sFinal t sourceEnv targetEnv f first second rest targetHead targetTail
        tailNonempty result run noTypeError envRelated
      · intro headResult sMiddle headRun headNotType
        exact headIH s sMiddle t sourceEnv targetEnv f aux auxMiddle [targetHead] headResult clockBounded headRun
          headNotType headCompiled headLocations annotations headVars headInstalled envRelated states
      · intro sMiddle sLast tailResult tMiddle fMiddle tailRun tailNotType middleStates middleEnv middleAnnotations growth maxApp middleClock
        have tailCompiled : compileExpsHOL sMiddle.maxApp (second :: rest) auxMiddle = (targetTail, finalAux) := by
          simpa [maxApp] using tailCompile
        exact tailIH sMiddle sLast tMiddle sourceEnv targetEnv fMiddle auxMiddle finalAux targetTail tailResult (by omega)
          tailRun tailNotType tailCompiled tailLocations middleAnnotations tailVars
          (codeInstalled_subspt installed growth) middleEnv middleStates

/-- Bounded singleton simulations imply the bounded simulation for all
expression lists, preserving the same clock limit across sequencing. -/
theorem expressionSimulationBelow_lists {C F : Type} (clockBound : Nat)
    (singleton : ∀ expression : ClosLang.Exp, expressionSimulationBelow (C := C) (F := F) clockBound [expression]) :
    ∀ expressions, expressionSimulationBelow (C := C) (F := F) clockBound expressions := by
  intro expressions
  induction expressions with
  | nil => exact expressionSimulation_below clockBound [] expressionSimulation_nil
  | cons first rest ih =>
    cases rest with
    | nil => exact singleton first
    | cons second tail => exact expressionSimulationBelow_cons clockBound first second tail (singleton first) ih

/-- Proof-side helper: the singleton operation list `[.op trace op args]` keeps
    its argument list's location annotations. No separately named HOL original;
    it only unfolds `everyFnLocationSome`. -/
theorem everyFnLocationSome_op {trace : BackendCommon.Tra} {op : ClosLang.Op}
    {args : List ClosLang.Exp} :
    ClosProps.everyFnLocationSome [.op trace op args] → ClosProps.everyFnLocationSome args := by
  intro h
  simpa [ClosProps.everyFnLocationSome, ClosProps.fnLocationSomeExp] using h

/-- Proof-side helper: as `everyFnLocationSome_op`, for the variable annotations.
    No separately named HOL original; it only unfolds `everyFnVarsSome`. -/
theorem everyFnVarsSome_op {trace : BackendCommon.Tra} {op : ClosLang.Op}
    {args : List ClosLang.Exp} :
    ClosProps.everyFnVarsSome [.op trace op args] → ClosProps.everyFnVarsSome args := by
  intro h
  simpa [ClosProps.everyFnVarsSome, ClosProps.fnVarsSomeExp] using h

/-- Proof-side helper: the singleton call list `[.call trace ticks location args]`
    keeps its argument list's variable annotations. No separately named HOL
    original; it only unfolds `everyFnVarsSome`. -/
theorem everyFnVarsSome_call {trace : BackendCommon.Tra} {ticks location : Nat}
    {args : List ClosLang.Exp} :
    ClosProps.everyFnVarsSome [.call trace ticks location args] →
      ClosProps.everyFnVarsSome args := by
  intro h
  simpa [ClosProps.everyFnVarsSome, ClosProps.fnVarsSomeExp] using h

/- Common continuation of the ClosToBvl operator-simulation proofs: split the
compilation equality `equal`, annotate the argument list with its location and
variable facts, and rewrite the argument run. Flapjack-specific proof
infrastructure (no HOL original).

Hygiene is disabled on purpose: the step consumes the conventional local
hypotheses `compile`, `wholeCompiled`, `locations`, `varsAnnotated`, `run`
bound by the surrounding case analysis. -/
set_option hygiene false in
macro "closArgsSplit" : tactic =>
  `(tactic| (
    have equal := compile.symm.trans wholeCompiled
    cases equal
    have argsLoc := everyFnLocationSome_op locations
    have argsVars := everyFnVarsSome_op varsAnnotated
    rw [ClosSem.evaluate, ClosSem.fixClock_evaluate] at run))

/- Close the error branch of a ClosToBvl operator simulation from the
`errorEq` hypothesis and the type-error flag `noTypeError`. Flapjack-specific
proof infrastructure (no HOL original).

Hygiene is disabled on purpose: the step consumes the conventional local
hypotheses `appRun`, `errorEq`, `noTypeError`, `run` of the surrounding case. -/
set_option hygiene false in
macro "closAppRunError" : tactic =>
  `(tactic| (
    simp [appRun] at run
    apply False.elim
    apply noTypeError
    simpa [errorEq] using run.1.symm))

end Flapjack.Compiler.Backend.ClosToBvl
