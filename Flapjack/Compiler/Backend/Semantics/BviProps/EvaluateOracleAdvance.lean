module

public import Flapjack.Compiler.Backend.Semantics.BviProps.ApplyFields
public import Flapjack.Misc.ShiftSeq
public import Flapjack.Misc.List
public import Flapjack.Misc.ProofTactics

@[expose] public section

/-! Oracle-shift and installed-code invariants for BVI evaluation. -/
namespace Flapjack.Compiler.Backend.BviProps
open Flapjack.Compiler.Backend.BvlSem (Value)
open Flapjack.Compiler.Backend.BviSem
open Flapjack.SemanticPrimitivesHOL (Result)

namespace OracleAdvanceCarrier
/-- Canonical BVI state finite-support view roundtrip. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : BviStateBroad C F, (BviState.ofBroad s).toBroad = s) ∧
      (∀ s : BviState C F, BviState.ofBroad s.toBroad = s) :=
  BviSem.holFmapAsFiniteSupportWitness
end OracleAdvanceCarrier

/-- The code trees installed by the first `n` oracle configurations. -/
private def oracleTrees {C : Type} (oracle : CompileOracle C) (n : Nat) :
    List (Spt (Nat × Bvi.Exp)) :=
  (Flapjack.genlist oracle n).map (fun entry => sptFromAList entry.2)

/-- The oracle advances by a finite shift and the code is the left fold of the
corresponding installed code trees over the old code. -/
private def codeAdvance {C F : Type} (source next : BviState C F) : Prop :=
  ∃ n : Nat,
    next.compileOracle = Flapjack.holShiftSeq n source.compileOracle ∧
      next.code = (oracleTrees source.compileOracle n).foldl sptUnion source.code

private theorem genlist_add_bvi {α : Type} (f : Nat → α) (a b : Nat) :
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
  rw [genlist_add_bvi]
  have hshift : (fun i => oracle (a + i)) = Flapjack.holShiftSeq a oracle := by
    funext i
    simp [Flapjack.holShiftSeq, Nat.add_comm]
  rw [hshift, List.map_append]

private theorem codeAdvance_refl {C F : Type} (source : BviState C F) :
    codeAdvance source source := by
  refine ⟨0, ?_, ?_⟩
  · funext i
    simp [Flapjack.holShiftSeq]
  · simp [oracleTrees, Flapjack.genlist]

private theorem codeAdvance_congr_right {C F : Type} {source middle next : BviState C F}
    (advance : codeAdvance source middle) (hcode : next.code = middle.code)
    (horacle : next.compileOracle = middle.compileOracle) :
    codeAdvance source next := by
  rcases advance with ⟨n, hor, hc⟩
  exact ⟨n, horacle.trans hor, hcode.trans hc⟩

private theorem codeAdvance_same {C F : Type} (source next : BviState C F)
    (hcode : next.code = source.code)
    (horacle : next.compileOracle = source.compileOracle) :
    codeAdvance source next :=
  codeAdvance_congr_right (codeAdvance_refl source) hcode horacle

private theorem codeAdvance_trans {C F : Type} {source middle next : BviState C F}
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

private theorem codeAdvance_install {C F : Type} (args : List Value)
    (source next : BviState C F) (value : Value)
    (run : doApp .install args source = .val (value, next)) :
    codeAdvance source next := by
  simp only [doApp] at run
  unfoldSplit doInstall
  repeat' split at run
  all_goals simp_all
  rcases run with ⟨rfl, rfl⟩
  refine ⟨1, ?_, ?_⟩
  · funext i
    simp [Flapjack.holShiftSeq]
  · simp_all [oracleTrees, Flapjack.genlist]

private theorem codeAdvance_doApp {C F : Type} (op : ClosLang.Op)
    (args : List Value) (source next : BviState C F) (value : Value)
    (run : doApp op args source = .val (value, next)) :
    codeAdvance source next := by
  by_cases install : op = .install
  · subst install
    exact codeAdvance_install args source next value run
  · have hcode := doApp_code op source next args value ⟨run, install⟩
    have horacle := doApp_oracle op source next args value ⟨run, install⟩
    exact codeAdvance_same source next hcode horacle.1

private theorem codeAdvance_decClock {C F : Type} (n : Nat) (source : BviState C F) :
    codeAdvance source (decClock n source) :=
  codeAdvance_same source (decClock n source) rfl rfl

private theorem evaluate_codeAdvance {C F : Type} (expressions : List Bvi.Exp)
    (env : List Value) (state : BviState C F) :
    codeAdvance state (evaluate expressions env state).2 := by
  refine clockWeightInduction (α := List Bvi.Exp) (σ := BviState C F) (·.clock)
    expsWeight
    (motive := fun expressions state => ∀ env,
      codeAdvance state (evaluate expressions env state).2) ?_
    expressions state env
  intro expressions state exprIH₀ smaller₀
  have exprIH := fun (es : List Bvi.Exp) (env' : List Value)
      (s : BviState C F) h1 h2 => exprIH₀ es s h1 h2 env'
  have smaller := fun (es : List Bvi.Exp) (env' : List Value)
      (s : BviState C F) h => smaller₀ es s h env'
  intro env
  cases expressions with
  | nil => simpa [evaluate] using codeAdvance_refl state
  | cons first rest =>
    cases rest with
    | cons second tail =>
      have headAdvance := exprIH [first] env state (by omega) (by
        simp only [expsWeight] at ⊢
        omega)
      have headClock := evaluate_clock_le [first] env state
      rw [evaluate, fixClock_evaluate]
      cases headRun : evaluate [first] env state with
      | mk result next =>
        simp only [headRun] at headAdvance headClock
        cases result with
        | err error => exact headAdvance
        | val values =>
          dsimp only
          have tailAdvance := exprIH (second :: tail) env next (by omega) (by
            simp only [expsWeight] at ⊢
            omega)
          cases tailRun : evaluate (second :: tail) env next with
          | mk result last =>
            simp only [tailRun] at tailAdvance
            cases result with
            | err error => exact codeAdvance_trans headAdvance tailAdvance
            | val tail =>
              exact codeAdvance_trans headAdvance tailAdvance
    | nil =>
      cases first with
      | var index =>
        rw [evaluate]
        split
        · simpa using codeAdvance_refl state
        · simpa using codeAdvance_refl state
      | ifThenElse condition yes no =>
        have firstAdvance := exprIH [condition] env state (by omega) (by
          simp only [expsWeight, expWeight] at ⊢
          omega)
        have firstClock := evaluate_clock_le [condition] env state
        rw [evaluate, fixClock_evaluate]
        cases firstRun : evaluate [condition] env state with
        | mk result next =>
          simp only [firstRun] at firstAdvance firstClock
          cases result with
          | err error => exact firstAdvance
          | val values =>
            dsimp only
            split
            · exact firstAdvance
            · exact codeAdvance_trans firstAdvance
                (exprIH [yes] env next (by omega) (by
                  simp only [expsWeight, expWeight] at ⊢
                  omega))
            · exact codeAdvance_trans firstAdvance
                (exprIH [no] env next (by omega) (by
                  simp only [expsWeight, expWeight] at ⊢
                  omega))
      | «let» bindings body =>
        have firstAdvance := exprIH bindings env state (by omega) (by
          simp only [expsWeight, expWeight] at ⊢
          omega)
        have firstClock := evaluate_clock_le bindings env state
        rw [evaluate, fixClock_evaluate]
        cases firstRun : evaluate bindings env state with
        | mk result next =>
          simp only [firstRun] at firstAdvance firstClock
          cases result with
          | err error => exact firstAdvance
          | val values =>
            exact codeAdvance_trans firstAdvance
              (exprIH [body] (values ++ env) next (by omega) (by
                simp only [expsWeight, expWeight] at ⊢
                omega))
      | raise body =>
        have bodyAdvance := exprIH [body] env state (by omega) (by
          simp only [expsWeight, expWeight] at ⊢
          omega)
        rw [evaluate]
        cases bodyRun : evaluate [body] env state with
        | mk result next =>
          simp only [bodyRun] at bodyAdvance
          cases result with
          | val values => exact bodyAdvance
          | err error => exact bodyAdvance
      | «return» args =>
        have argsAdvance := exprIH args env state (by omega) (by
          simp only [expsWeight, expWeight] at ⊢
          omega)
        rw [evaluate]
        cases argsRun : evaluate args env state with
        | mk result next =>
          simp only [argsRun] at argsAdvance
          cases result with
          | val values => exact argsAdvance
          | err error => exact argsAdvance
      | tick body =>
        rw [evaluate]
        split
        · simpa using codeAdvance_refl state
        · have bodyAdvance := smaller [body] env (decClock 1 state) (by
            simp only [decClock]
            omega)
          exact codeAdvance_trans (codeAdvance_decClock 1 state) bodyAdvance
      | op op args =>
        have firstAdvance := exprIH args env state (by omega) (by
          simp only [expsWeight, expWeight] at ⊢
          omega)
        rw [evaluate, fixClock_evaluate]
        cases firstRun : evaluate args env state with
        | mk result next =>
          simp only [firstRun] at firstAdvance
          cases result with
          | err error => exact firstAdvance
          | val values =>
            cases appRun : doApp op values.reverse next with
            | err error => simpa [appRun] using firstAdvance
            | val pair =>
              obtain ⟨value, last⟩ := pair
              simpa [appRun] using
                codeAdvance_trans firstAdvance
                  (codeAdvance_doApp op values.reverse next last value appRun)
      | force location index =>
        rw [evaluate]
        split
        · simpa using codeAdvance_refl state
        · split
          · simpa using codeAdvance_refl state
          · simpa using codeAdvance_refl state
          · simpa using codeAdvance_refl state
          · split
            · simpa using codeAdvance_refl state
            · rename_i args body found
              split
              · exact codeAdvance_same state _ rfl rfl
              · have bodyAdvance := smaller [body] args (decClock 1 state) (by
                  simp only [decClock]
                  omega)
                have beforeBody :=
                  codeAdvance_trans (codeAdvance_decClock 1 state) bodyAdvance
                cases bodyRun : evaluate [body] args (decClock 1 state) with
                | mk result next =>
                  simp only [bodyRun] at beforeBody
                  cases result with
                  | val values => exact beforeBody
                  | err error =>
                    cases error with
                    | abort reason => exact beforeBody
                    | raise payload =>
                      cases payload with
                      | exn value => exact beforeBody
                      | ret values => exact beforeBody
      | call ticks dest args handler =>
        have argsAdvance := exprIH args env state (by omega) (by
          cases handler
          · simp only [expsWeight, expWeight] at ⊢
            omega
          · simp only [expsWeight, expWeight] at ⊢
            omega)
        have argsClock := evaluate_clock_le args env state
        rw [evaluate]
        split
        · simpa using codeAdvance_refl state
        · rw [fixClock_evaluate]
          cases argsRun : evaluate args env state with
          | mk result next =>
            simp only [argsRun] at argsAdvance argsClock
            cases result with
            | err error => exact argsAdvance
            | val values =>
              dsimp only
              split
              · exact argsAdvance
              · rename_i selected body found
                split
                · exact argsAdvance
                · have calledAdvance :=
                    smaller [body] selected (decClock (ticks + 1) next) (by
                      simp only [decClock]
                      omega)
                  have calledClock :=
                    evaluate_clock_le [body] selected (decClock (ticks + 1) next)
                  rw [fixClock_evaluate]
                  cases callRun : evaluate [body] selected (decClock (ticks + 1) next) with
                  | mk callResult called =>
                    simp only [callRun] at calledAdvance calledClock
                    have beforeHandler := codeAdvance_trans argsAdvance
                      (codeAdvance_trans (codeAdvance_decClock (ticks + 1) next)
                        calledAdvance)
                    cases callResult with
                    | val values => exact beforeHandler
                    | err error =>
                      cases error with
                      | abort reason => exact beforeHandler
                      | raise payload =>
                        cases payload with
                        | ret values => exact beforeHandler
                        | exn value =>
                          cases handler with
                          | none => exact beforeHandler
                          | some handler =>
                            dsimp only
                            have handlerAdvance :=
                              smaller [handler] (value :: env) called (by
                                simp only [decClock] at calledClock
                                omega)
                            cases handlerRun : evaluate [handler] (value :: env) called with
                            | mk handledResult final =>
                              simp only [handlerRun] at handlerAdvance
                              cases handledResult with
                              | val values => exact codeAdvance_trans beforeHandler handlerAdvance
                              | err error =>
                                cases error with
                                | abort reason =>
                                  exact codeAdvance_trans beforeHandler handlerAdvance
                                | raise payload =>
                                  cases payload with
                                  | exn value =>
                                    exact codeAdvance_trans beforeHandler handlerAdvance
                                  | ret values =>
                                    exact codeAdvance_trans beforeHandler handlerAdvance
      | letCall rets ticks dest args body =>
        have argsAdvance := exprIH args env state (by omega) (by
          simp only [expsWeight, expWeight] at ⊢
          omega)
        have argsClock := evaluate_clock_le args env state
        rw [evaluate, fixClock_evaluate]
        cases argsRun : evaluate args env state with
        | mk result next =>
          simp only [argsRun] at argsAdvance argsClock
          cases result with
          | err error => exact argsAdvance
          | val values =>
            dsimp only
            split
            · exact argsAdvance
            · rename_i selected callee found
              split
              · exact argsAdvance
              · have calledAdvance :=
                  smaller [callee] selected (decClock (ticks + 1) next) (by
                    simp only [decClock]
                    omega)
                have calledClock :=
                  evaluate_clock_le [callee] selected (decClock (ticks + 1) next)
                rw [fixClock_evaluate]
                cases callRun : evaluate [callee] selected (decClock (ticks + 1) next) with
                | mk callResult called =>
                  simp only [callRun] at calledAdvance calledClock
                  have beforeBody := codeAdvance_trans argsAdvance
                    (codeAdvance_trans (codeAdvance_decClock (ticks + 1) next)
                      calledAdvance)
                  cases callResult with
                  | val values => exact beforeBody
                  | err error =>
                    cases error with
                    | abort reason => exact beforeBody
                    | raise payload =>
                      cases payload with
                      | exn value => exact beforeBody
                      | ret values =>
                        dsimp only
                        split
                        · have bodyAdvance :=
                            smaller [body] (values ++ env) called (by
                              simp only [decClock] at calledClock
                              omega)
                          exact codeAdvance_trans beforeBody bodyAdvance
                        · exact beforeBody

/-- HOL `GENLIST_add_split`: splitting a generated list at its prefix. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "GENLIST_add_split"]
theorem genlistAddSplitHOL {α : Type} (f : Nat → α) (a b : Nat) :
    Flapjack.genlist f a ++ Flapjack.genlist (fun i => f (a + i)) b =
      Flapjack.genlist f (a + b) :=
  (genlist_add_bvi f a b).symm

/-- HOL `FOLDL_union_GENLIST_split`: the installed code union over a split
generated oracle prefix equals the union over the combined prefix. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml"
  "FOLDL_union_GENLIST_split"]
theorem foldlUnionGenlistSplitHOL {α β : Type} (c : Spt α)
    (f : Nat → β × List (Nat × α)) (a b : Nat) :
    List.foldl sptUnion
        (List.foldl sptUnion c
          ((Flapjack.genlist f a).map (fun entry => sptFromAList entry.2)))
        ((Flapjack.genlist (fun i => f (i + a)) b).map
          (fun entry => sptFromAList entry.2)) =
      List.foldl sptUnion c
        ((Flapjack.genlist f (a + b)).map
          (fun entry => sptFromAList entry.2)) := by
  have hfun : (fun i => f (i + a)) = (fun i => f (a + i)) := by
    funext i
    rw [Nat.add_comm]
  rw [hfun, ← genlistAddSplitHOL, List.map_append, List.foldl_append]

/-- HOL `evaluate_code`: evaluation advances the compiler oracle by a finite
shift and installs exactly the oracle's code trees by left fold of `union`.
Length note: HOL is 50 lines (383-432), Lean is 16 lines plus 384 lines of
new oracle-advance helpers (400 total, about 8x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "evaluate_code"
  (fmap_as_finite_support := [refs])]
theorem evaluateCode {C F : Type} (xs : List Bvi.Exp) (env : List Value)
    (source : BviState C F) (vs : BviResult) (next : BviState C F)
    (run : evaluate xs env source = (vs, next)) :
    ∃ n : Nat,
      next.compileOracle = Flapjack.holShiftSeq n source.compileOracle ∧
        next.code = ((Flapjack.genlist source.compileOracle n).map
          (fun entry => sptFromAList entry.2)).foldl sptUnion source.code := by
  have advance := evaluate_codeAdvance xs env source
  rw [run] at advance
  exact advance

end Flapjack.Compiler.Backend.BviProps
