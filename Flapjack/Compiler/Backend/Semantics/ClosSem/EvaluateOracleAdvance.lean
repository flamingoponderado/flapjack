module

public import Flapjack.Compiler.Backend.Semantics.ClosSem.Install
public import Flapjack.Compiler.Backend.Semantics.ClosSem.ApplyCode
public import Flapjack.Compiler.Backend.Semantics.ClosSem.EvaluateClock
public import Flapjack.Compiler.Backend.Semantics.ClosSem.EvaluateClockShift
public import Flapjack.Misc.List
public import Flapjack.FiniteMap.DomExact

@[expose] public section

/-! Unrestricted oracle advancement in the proof-side closure evaluator.
These untagged definitions and induction cases are Flapjack infrastructure;
the corresponding HOL result is stated in `ClosKnown.Proofs.OracleGlobals`. -/
namespace Flapjack.Compiler.Backend.ClosSem
open Flapjack.SemanticPrimitivesHOL

/-- The second oracle is a finite shift of the first. -/
def OracleAdvance {α : Type} (left right : Nat → α) : Prop :=
  ∃ n, right = Flapjack.holShiftSeq n left

/-- The code entries installed by the first `n` oracle configurations. -/
def oracleCodeEntries {C : Type} (oracle : CompileOracle C) (n : Nat) :
    List (Nat × Nat × ClosLang.Exp) :=
  (Flapjack.genlist oracle n).flatMap (fun entry => entry.2.2)

/-- A stronger version of `OracleAdvance` that also records the installed code
and its distinctness/disjointness invariants. -/
def TraceAdvance {C F : Type} (source next : State C F) : Prop :=
  ∃ n : Nat,
    next.compileOracle = Flapjack.holShiftSeq n source.compileOracle ∧
      next.code = source.code.updateListEq (oracleCodeEntries source.compileOracle n) ∧
      ((oracleCodeEntries source.compileOracle n).map Prod.fst).Nodup ∧
      ∀ key ∈ (oracleCodeEntries source.compileOracle n).map Prod.fst,
        source.code.lookup key = none

private theorem fmExt {α β : Type} {m1 m2 : HolFiniteMapExact α β}
    (h : ∀ key, m1.lookup key = m2.lookup key) : m1 = m2 := by
  cases m1 with
  | mk lookup1 support1 =>
    cases m2 with
    | mk lookup2 support2 =>
      have hlookup : lookup1 = lookup2 := funext h
      subst hlookup
      rfl

private theorem updateListEq_nil_local {α β : Type} [DecidableEq α]
    (map : HolFiniteMapExact α β) :
    map.updateListEq ([] : List (α × β)) = map := by
  apply fmExt
  intro key
  simp [FUPDATE_LIST_HOL]

private theorem updateListEq_append_local {α β : Type} [DecidableEq α]
    (map : HolFiniteMapExact α β) (first second : List (α × β)) :
    map.updateListEq (first ++ second) = (map.updateListEq first).updateListEq second := by
  apply fmExt
  intro key
  simp only [HolFiniteMapExact.lookup_updateListEq]
  induction first generalizing map with
  | nil =>
    simp [updateListEq_nil_local, FUPDATE_LIST_HOL]
  | cons entry rest ih =>
    simp only [List.cons_append, FUPDATE_LIST_HOL_cons]
    exact ih (map.updateEq entry)

private theorem genlist_add {α : Type} (f : Nat → α) (a b : Nat) :
    Flapjack.genlist f (a + b) =
      Flapjack.genlist f a ++ Flapjack.genlist (fun i => f (a + i)) b := by
  rw [Flapjack.genlist_range, Flapjack.genlist_range, Flapjack.genlist_range,
    List.range_add, List.map_append]
  simp only [List.map_map, Function.comp_def]

private theorem oracleCodeEntries_shift {C : Type} (oracle : CompileOracle C) (a b : Nat) :
    oracleCodeEntries oracle (a + b) =
      oracleCodeEntries oracle a ++
        oracleCodeEntries (Flapjack.holShiftSeq a oracle) b := by
  unfold oracleCodeEntries
  rw [genlist_add]
  have hshift : Flapjack.holShiftSeq a oracle = fun i => oracle (a + i) := by
    funext i
    simp [Flapjack.holShiftSeq, Nat.add_comm]
  rw [hshift]
  simp only [List.flatMap_append]

theorem traceAdvance_refl {C F : Type} (source : State C F) : TraceAdvance source source := by
  refine ⟨0, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [Flapjack.holShiftSeq]
  · simp [oracleCodeEntries, Flapjack.genlist, updateListEq_nil_local]
  · simp [oracleCodeEntries, Flapjack.genlist]
  · simp [oracleCodeEntries, Flapjack.genlist]

theorem traceAdvance_congr_right {C F : Type} {source middle next : State C F}
    (h : TraceAdvance source middle) (hcode : next.code = middle.code)
    (horacle : next.compileOracle = middle.compileOracle) :
    TraceAdvance source next := by
  obtain ⟨n, hor, hc, hnd, hds⟩ := h
  exact ⟨n, horacle.trans hor, hcode.trans hc, hnd, hds⟩

theorem traceAdvance_same {C F : Type} (source next : State C F)
    (hcode : next.code = source.code)
    (horacle : next.compileOracle = source.compileOracle) :
    TraceAdvance source next :=
  traceAdvance_congr_right (traceAdvance_refl source) hcode horacle

theorem traceAdvance_trans {C F : Type} {source middle next : State C F}
    (first : TraceAdvance source middle) (second : TraceAdvance middle next) :
    TraceAdvance source next := by
  obtain ⟨n, hor1, hcode1, hnodup1, hdisj1⟩ := first
  obtain ⟨m, hor2, hcode2, hnodup2, hdisj2⟩ := second
  have hentries : oracleCodeEntries source.compileOracle (n + m) =
      oracleCodeEntries source.compileOracle n ++
        oracleCodeEntries middle.compileOracle m := by
    rw [oracleCodeEntries_shift, hor1]
  refine ⟨n + m, ?_, ?_, ?_, ?_⟩
  · rw [hor2, hor1]
    funext i
    simp [Flapjack.holShiftSeq, Nat.add_comm, Nat.add_left_comm]
  · rw [hcode2, hcode1, hentries, updateListEq_append_local]
  · rw [hentries, List.map_append, List.nodup_append]
    refine ⟨hnodup1, hnodup2, ?_⟩
    intro first hfirst second hsecond
    have hnone := hdisj2 second hsecond
    have hdom : first ∈ middle.code.dom := by
      rw [hcode1, Flapjack.dom_updateListEq]
      exact Or.inr hfirst
    intro same
    rw [same] at hdom
    exact hdom hnone
  · intro key hkey
    rw [hentries, List.map_append] at hkey
    rcases List.mem_append.mp hkey with hkey1 | hkey2
    · exact hdisj1 key hkey1
    · have hnone := hdisj2 key hkey2
      by_contra hne
      have hdom : key ∈ middle.code.dom := by
        rw [hcode1, Flapjack.dom_updateListEq]
        exact Or.inl hne
      exact hdom hnone

theorem traceAdvance_oracle {C F : Type} {source next : State C F}
    (h : TraceAdvance source next) :
    OracleAdvance source.compileOracle next.compileOracle := by
  obtain ⟨n, hor, _, _, _⟩ := h
  exact ⟨n, hor⟩

/-- Installation advances the oracle and installs exactly its auxiliary code. -/
theorem doInstall_traceAdvance {C F : Type} (values : List Value)
    (source next : State C F) (result : Result (List ClosLang.Exp) Value)
    (run : doInstall values source = (result, next)) :
    TraceAdvance source next := by
  by_cases typeError : result = .err (.abort .typeError)
  · subst result
    have nextEq : next = source := by
      unfold doInstall at run
      repeat' first | split at run | simp_all
    subst next
    exact traceAdvance_refl source
  · obtain ⟨_byteValue, _wordValue, _bytes, _words, _config, _expressions,
      auxiliary, _nextConfig, _, _, _, oracleRun, _, fresh, nodup, _,
      _, nextEq, _⟩ :=
      doInstall_nonType_parts values source next result run typeError
    have hentries : oracleCodeEntries source.compileOracle 1 = auxiliary := by
      simp [oracleCodeEntries, Flapjack.genlist, oracleRun, List.flatMap]
    rw [nextEq]
    refine ⟨1, ?_, ?_, ?_, ?_⟩
    · rfl
    · rw [hentries]
    · rw [hentries]
      exact nodup
    · rw [hentries]
      exact fresh

/-- Oracle-and-code advancement for every result of an expression evaluation. -/
def EvaluateOracleAdvanceAt {C F : Type} (source : State C F)
    (expressions : List ClosLang.Exp) : Prop :=
  ∀ (env : List Value) (result : Result (List Value) Value) (next : State C F),
    evaluate expressions env source = (result, next) → TraceAdvance source next

/-- Empty expression lists leave the oracle unchanged. -/
theorem evaluate_nil_oracleAdvance {C F : Type} (source : State C F) :
    EvaluateOracleAdvanceAt source [] := by
  intro env result next run
  simp [evaluate] at run
  obtain ⟨_, rfl⟩ := run
  exact traceAdvance_refl _

/-- Variable evaluation leaves the oracle unchanged. -/
theorem evaluate_var_oracleAdvance {C F : Type} (trace : BackendCommon.Tra) (index : Nat)
    (source : State C F) : EvaluateOracleAdvanceAt source [.var trace index] := by
  intro env result next run
  simp only [evaluate] at run
  split at run
  all_goals simp_all [traceAdvance_refl]

/-- Closure creation leaves the oracle unchanged. -/
theorem evaluate_fn_oracleAdvance {C F : Type} (name : Flapjack.Basis.Pure.MlString.MlString)
    (location : Option Nat) (selected : Option (List Nat)) (arity : Nat) (body : ClosLang.Exp)
    (source : State C F) :
    EvaluateOracleAdvanceAt source [.fn name location selected arity body] := by
  intro env result next run
  rw [evaluate.eq_def] at run
  dsimp only at run
  repeat' split at run
  all_goals simp_all [traceAdvance_refl]

/-- Sequencing composes the oracle shifts of its two evaluations. -/
theorem evaluate_cons_oracleAdvance {C F : Type} (first second : ClosLang.Exp)
    (rest : List ClosLang.Exp)
    (source : State C F) (firstIH : EvaluateOracleAdvanceAt source [first])
    (restIH : ∀ state : State C F, state.clock ≤ source.clock →
      EvaluateOracleAdvanceAt state (second :: rest)) :
    EvaluateOracleAdvanceAt source (first :: second :: rest) := by
  intro env result next run
  rw [evaluate, fixClock_evaluate] at run
  cases firstRun : evaluate [first] env source with
  | mk firstResult middle =>
    have firstGrowth := firstIH env firstResult middle firstRun
    have middleClock : middle.clock ≤ source.clock := by
      have h := evaluate_clock_le [first] env source
      simpa [firstRun] using h
    rw [firstRun] at run
    cases firstResult with
    | err error =>
      cases run
      exact firstGrowth
    | val values =>
      dsimp only at run
      cases restRun : evaluate (second :: rest) env middle with
      | mk restResult last =>
        have restGrowth := restIH middle middleClock env restResult last restRun
        rw [restRun] at run
        cases restResult
        all_goals cases run
        all_goals exact traceAdvance_trans firstGrowth restGrowth

/-- Raising a value retains the operand's oracle shift. -/
theorem evaluate_raise_oracleAdvance {C F : Type} (trace : BackendCommon.Tra) (body : ClosLang.Exp)
    (source : State C F) (bodyIH : EvaluateOracleAdvanceAt source [body]) :
    EvaluateOracleAdvanceAt source [.raise trace body] := by
  intro env result next run
  rw [evaluate] at run
  cases bodyRun : evaluate [body] env source with
  | mk bodyResult middle =>
    have growth := bodyIH env bodyResult middle bodyRun
    rw [bodyRun] at run
    cases bodyResult
    all_goals cases run
    all_goals exact growth

/-- A tick changes only the clock before evaluating its body. -/
theorem evaluate_tick_oracleAdvance {C F : Type} (trace : BackendCommon.Tra) (body : ClosLang.Exp)
    (source : State C F) (bodyIH : EvaluateOracleAdvanceAt (decClock 1 source) [body]) :
    EvaluateOracleAdvanceAt source [.tick trace body] := by
  intro env result next run
  by_cases zero : source.clock = 0
  · simp [evaluate, zero] at run
    obtain ⟨_, rfl⟩ := run
    exact traceAdvance_refl _
  · have bodyRun : evaluate [body] env (decClock 1 source) = (result, next) := by
      simpa [evaluate, zero] using run
    exact traceAdvance_trans (traceAdvance_same source (decClock 1 source) rfl rfl)
      (bodyIH env result next bodyRun)

/-- Let bindings compose oracle shifts from bindings and body. -/
theorem evaluate_let_oracleAdvance {C F : Type} (trace : BackendCommon.Tra)
    (bindings : List ClosLang.Exp) (body : ClosLang.Exp) (source : State C F)
    (bindingsIH : EvaluateOracleAdvanceAt source bindings)
    (bodyIH : ∀ state : State C F, state.clock ≤ source.clock →
      EvaluateOracleAdvanceAt state [body]) :
    EvaluateOracleAdvanceAt source [.let trace bindings body] := by
  intro env result next run
  rw [evaluate, fixClock_evaluate] at run
  cases bindingsRun : evaluate bindings env source with
  | mk bindingsResult middle =>
    have growth := bindingsIH env bindingsResult middle bindingsRun
    have middleClock : middle.clock ≤ source.clock := by
      have h := evaluate_clock_le bindings env source
      simpa [bindingsRun] using h
    rw [bindingsRun] at run
    cases bindingsResult with
    | err error =>
      cases run
      exact growth
    | val values =>
      exact traceAdvance_trans growth
        (bodyIH middle middleClock (values ++ env) result next run)

/-- Handlers compose oracle shifts from the body and a raised-value handler. -/
theorem evaluate_handle_oracleAdvance {C F : Type} (trace : BackendCommon.Tra)
    (body handler : ClosLang.Exp) (source : State C F)
    (bodyIH : EvaluateOracleAdvanceAt source [body])
    (handlerIH : ∀ state : State C F, state.clock ≤ source.clock →
      EvaluateOracleAdvanceAt state [handler]) :
    EvaluateOracleAdvanceAt source [.handle trace body handler] := by
  intro env result next run
  rw [evaluate, fixClock_evaluate] at run
  cases bodyRun : evaluate [body] env source with
  | mk bodyResult middle =>
    have growth := bodyIH env bodyResult middle bodyRun
    have middleClock : middle.clock ≤ source.clock := by
      have h := evaluate_clock_le [body] env source
      simpa [bodyRun] using h
    rw [bodyRun] at run
    cases bodyResult with
    | val values =>
      cases run
      exact growth
    | err error =>
      cases error with
      | abort reason =>
        cases run
        exact growth
      | raise value =>
        exact traceAdvance_trans growth
          (handlerIH middle middleClock (value :: env) result next run)

/-- Conditionals compose oracle shifts through the condition and selected branch. -/
theorem evaluate_if_oracleAdvance {C F : Type} (trace : BackendCommon.Tra)
    (condition yes no : ClosLang.Exp) (source : State C F)
    (conditionIH : EvaluateOracleAdvanceAt source [condition])
    (yesIH : ∀ state : State C F, state.clock ≤ source.clock →
      EvaluateOracleAdvanceAt state [yes])
    (noIH : ∀ state : State C F, state.clock ≤ source.clock →
      EvaluateOracleAdvanceAt state [no]) :
    EvaluateOracleAdvanceAt source [.ifThenElse trace condition yes no] := by
  intro env result next run
  rw [evaluate, fixClock_evaluate] at run
  cases testRun : evaluate [condition] env source with
  | mk testResult middle =>
    have growth := conditionIH env testResult middle testRun
    have middleClock : middle.clock ≤ source.clock := by
      have h := evaluate_clock_le [condition] env source
      simpa [testRun] using h
    rw [testRun] at run
    cases testResult with
    | err error =>
      cases run
      exact growth
    | val values =>
      dsimp only at run
      split at run
      · cases run
        exact growth
      · exact traceAdvance_trans growth (yesIH middle middleClock env result next run)
      · exact traceAdvance_trans growth (noIH middle middleClock env result next run)

/-- Recursive closure creation leaves the oracle unchanged before the body. -/
theorem evaluate_letrec_oracleAdvance {C F : Type} (names : List Flapjack.AstHOL.VarN)
    (location : Option Nat) (selected : Option (List Nat)) (functions : List (Nat × ClosLang.Exp))
    (body : ClosLang.Exp) (source : State C F) (bodyIH : EvaluateOracleAdvanceAt source [body]) :
    EvaluateOracleAdvanceAt source [.letrec names location selected functions body] := by
  intro env result next run
  rw [evaluate.eq_def] at run
  dsimp only at run
  repeat' split at run
  all_goals first
    | exact bodyIH _ result next run
    | simp_all [traceAdvance_refl]

/-- Ordinary operations preserve the oracle after evaluating their arguments. -/
theorem evaluate_ordinaryOp_oracleAdvance {C F : Type} (trace : BackendCommon.Tra)
    (op : ClosLang.Op) (args : List ClosLang.Exp) (notInstall : op ≠ .install)
    (notForce : op ≠ .thunkOp .forceThunk) (source : State C F)
    (argsIH : EvaluateOracleAdvanceAt source args) :
    EvaluateOracleAdvanceAt source [.op trace op args] := by
  intro env result next run
  rw [evaluate_ordinaryOp_eq trace op args env source notInstall notForce] at run
  cases argsRun : evaluate args env source with
  | mk argsResult middle =>
    have growth := argsIH env argsResult middle argsRun
    rw [argsRun] at run
    cases argsResult with
    | err error =>
      cases run
      exact growth
    | val values =>
      dsimp only at run
      cases appRun : doApp op values.reverse middle with
      | err error =>
        rw [appRun] at run
        cases run
        exact growth
      | val pair =>
        obtain ⟨value, final⟩ := pair
        rw [appRun] at run
        cases run
        have same := doApp_codeOracle op values.reverse middle next value appRun
        exact traceAdvance_congr_right growth same.1 same.2

/-- Installation composes argument, installation, and installed-program
oracle shifts, including the valid-install timeout case. -/
theorem evaluate_install_oracleAdvance {C F : Type} (trace : BackendCommon.Tra)
    (args : List ClosLang.Exp) (source : State C F) (argsIH : EvaluateOracleAdvanceAt source args)
    (programIH : ∀ program (state : State C F), state.clock < source.clock →
      EvaluateOracleAdvanceAt state program) :
    EvaluateOracleAdvanceAt source [.op trace .install args] := by
  intro env result next run
  rw [evaluate, fixClock_evaluate] at run
  cases argsRun : evaluate args env source with
  | mk argsResult middle =>
    have growth := argsIH env argsResult middle argsRun
    have middleClock : middle.clock ≤ source.clock := by
      have h := evaluate_clock_le args env source
      simpa [argsRun] using h
    rw [argsRun] at run
    cases argsResult with
    | err error =>
      cases run
      exact growth
    | val values =>
      dsimp only at run
      cases installRun : doInstall values.reverse middle with
      | mk installResult installed =>
        have installedGrowth : TraceAdvance middle installed :=
          doInstall_traceAdvance values.reverse middle installed installResult installRun
        rw [installRun] at run
        cases installResult with
        | err error =>
          cases run
          exact traceAdvance_trans growth installedGrowth
        | val program =>
          dsimp only at run
          cases programRun : evaluate program [] installed with
          | mk programResult final =>
            have installedClock :=
              doInstall_success_clock values.reverse middle installed program installRun
            have smaller : installed.clock < source.clock := by omega
            have finalGrowth :=
              programIH program installed smaller [] programResult final programRun
            rw [programRun] at run
            cases programResult
            all_goals cases run
            all_goals
              exact traceAdvance_trans growth (traceAdvance_trans installedGrowth finalGrowth)

/-- A forced thunk composes the oracle shifts of its arguments and generated call. -/
theorem evaluate_force_oracleAdvance {C F : Type} (trace : BackendCommon.Tra)
    (args : List ClosLang.Exp)
    (source : State C F) (argsIH : EvaluateOracleAdvanceAt source args)
    (forceIH : ∀ state : State C F, state.clock ≤ source.clock →
      EvaluateOracleAdvanceAt state [appUnit (.var .none 0)]) :
    EvaluateOracleAdvanceAt source [.op trace (.thunkOp .forceThunk) args] := by
  intro env result next run
  rw [evaluate, fixClock_evaluate] at run
  cases argsRun : evaluate args env source with
  | mk argsResult middle =>
    have growth := argsIH env argsResult middle argsRun
    have middleClock : middle.clock ≤ source.clock := by
      have h := evaluate_clock_le args env source
      simpa [argsRun] using h
    rw [argsRun] at run
    cases argsResult with
    | err error =>
      cases run
      exact growth
    | val values =>
      dsimp only at run
      cases dest : destThunk values middle.refs with
      | badRef | notThunk =>
        simp [dest] at run
        obtain ⟨_, rfl⟩ := run
        exact growth
      | isThunk mode value =>
        cases mode with
        | evaluated =>
          simp [dest] at run
          obtain ⟨_, rfl⟩ := run
          exact growth
        | notEvaluated =>
          simp only [dest] at run
          cases forceRun : evaluate [appUnit (.var .none 0)] [value] middle with
          | mk forceResult last =>
            have lastGrowth := forceIH middle middleClock [value] forceResult last forceRun
            rw [forceRun] at run
            cases forceResult with
            | err error =>
              cases run
              exact traceAdvance_trans growth lastGrowth
            | val forced =>
              dsimp only at run
              cases update : updateThunk values last.refs forced with
              | none =>
                simp [update] at run
                obtain ⟨_, rfl⟩ := run
                exact traceAdvance_trans growth lastGrowth
              | some refs =>
                simp [update] at run
                obtain ⟨_, rfl⟩ := run
                exact traceAdvance_trans growth (traceAdvance_congr_right lastGrowth rfl rfl)

/-- Application trace-advancement hypotheses at clocks below a bound. -/
def AppTraceAdvanceBelow {C F : Type} (clock : Nat) : Prop :=
  ∀ (location : Option Nat) (function : Value) (args : List Value)
    (source next : State C F) (result : Result (List Value) Value),
    source.clock < clock → evaluateApp location function args source = (result, next) →
    TraceAdvance source next

/-- One closure application composes body and remaining-argument shifts at
smaller clocks. -/
theorem evaluateApp_oracleAdvance {C F : Type} (location : Option Nat) (function : Value)
    (args : List Value) (source next : State C F) (result : Result (List Value) Value)
    (run : evaluateApp location function args source = (result, next))
    (bodyIH : ∀ (body : ClosLang.Exp) (env : List Value) (start final : State C F)
      (result : Result (List Value) Value), start.clock < source.clock →
      evaluate [body] env start = (result, final) → TraceAdvance start final)
    (appIH : AppTraceAdvanceBelow (C := C) (F := F) source.clock) : TraceAdvance source next := by
  cases args with
  | nil =>
    simp [evaluateApp] at run
    obtain ⟨_, rfl⟩ := run
    exact traceAdvance_refl _
  | cons first rest =>
    rw [evaluateApp] at run
    cases found : destClosure source.maxApp location function (first :: rest) with
    | none =>
      rw [found] at run
      cases run
      exact traceAdvance_refl _
    | some kind =>
      rw [found] at run
      cases kind with
      | partialApp value =>
        dsimp only at run
        split at run
        · simp at run
          obtain ⟨_, rfl⟩ := run
          exact traceAdvance_same source _ rfl rfl
        · simp [decClock] at run
          obtain ⟨_, rfl⟩ := run
          exact traceAdvance_same source _ rfl rfl
      | fullApp body env remaining =>
        dsimp only at run
        let cost := (first :: rest).length - remaining.length
        have positive : 0 < cost :=
          Nat.sub_pos_of_lt (destClosure_full_remaining_lt _ _ _ _ _ _ _ found)
        split at run
        · simp at run
          obtain ⟨_, rfl⟩ := run
          exact traceAdvance_same source _ rfl rfl
        · have smaller : (decClock cost source).clock < source.clock := by
            simp [decClock]
            omega
          rw [fixClock_evaluate] at run
          cases bodyRun : evaluate [body] env (decClock cost source) with
          | mk bodyResult middle =>
            have bodyGrowth : TraceAdvance source middle := by
              exact traceAdvance_trans (traceAdvance_same source (decClock cost source) rfl rfl)
                (bodyIH body env (decClock cost source) middle bodyResult smaller bodyRun)
            have clockLe : middle.clock ≤ (decClock cost source).clock := by
              have h := evaluate_clock_le [body] env (decClock cost source)
              simpa [bodyRun] using h
            rw [bodyRun] at run
            cases bodyResult with
            | err error =>
              cases run
              exact bodyGrowth
            | val values =>
              cases values with
              | nil =>
                cases run
                exact bodyGrowth
              | cons value tail =>
                cases tail with
                | nil =>
                  exact traceAdvance_trans bodyGrowth
                    (appIH location value remaining middle next result (by omega)
                      run)
                | cons other tail =>
                  cases run
                  exact bodyGrowth

/-- Application expressions compose oracle shifts through argument, function and
closure-application evaluation. -/
theorem evaluate_app_oracleAdvance {C F : Type} (trace : BackendCommon.Tra) (location : Option Nat)
    (function : ClosLang.Exp) (args : List ClosLang.Exp) (source : State C F)
    (argsIH : EvaluateOracleAdvanceAt source args)
    (functionIH : ∀ state : State C F, state.clock ≤ source.clock →
      EvaluateOracleAdvanceAt state [function])
    (appIH : AppTraceAdvanceBelow (C := C) (F := F) (source.clock + 1)) :
    EvaluateOracleAdvanceAt source [.app trace location function args] := by
  intro env result next run
  cases args with
  | nil =>
    simp [evaluate] at run
    obtain ⟨_, rfl⟩ := run
    exact traceAdvance_refl _
  | cons first rest =>
    rw [evaluate, fixClock_evaluate] at run
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at run
    cases argsRun : evaluate (first :: rest) env source with
    | mk argsResult middle =>
      have growth := argsIH env argsResult middle argsRun
      have middleClock : middle.clock ≤ source.clock := by
        have h := evaluate_clock_le (first :: rest) env source
        simpa [argsRun] using h
      rw [argsRun] at run
      cases argsResult with
      | err error =>
        cases run
        exact growth
      | val values =>
        rw [fixClock_evaluate] at run
        cases functionRun : evaluate [function] env middle with
        | mk functionResult last =>
          have lastGrowth := functionIH middle middleClock env functionResult last functionRun
          rw [functionRun] at run
          cases functionResult with
          | err error =>
            cases run
            exact traceAdvance_trans growth lastGrowth
          | val functions =>
            have lastClock : last.clock ≤ source.clock := by
              have h := evaluate_clock_le [function] env middle
              simp only [functionRun] at h
              omega
            exact traceAdvance_trans growth (traceAdvance_trans lastGrowth
              (appIH location _ values last next result (by omega) run))

/-- A direct call composes oracle shifts through its arguments and selected body. -/
theorem evaluate_call_oracleAdvance {C F : Type} (trace : BackendCommon.Tra) (ticks location : Nat)
    (args : List ClosLang.Exp) (source : State C F) (argsIH : EvaluateOracleAdvanceAt source args)
    (bodyIH : ∀ body (state : State C F), state.clock < source.clock →
      EvaluateOracleAdvanceAt state [body]) :
    EvaluateOracleAdvanceAt source [.call trace ticks location args] := by
  intro env result next run
  rw [evaluate, fixClock_evaluate] at run
  cases argsRun : evaluate args env source with
  | mk argsResult middle =>
    have growth := argsIH env argsResult middle argsRun
    have middleClock : middle.clock ≤ source.clock := by
      have h := evaluate_clock_le args env source
      simpa [argsRun] using h
    rw [argsRun] at run
    cases argsResult with
    | err error =>
      cases run
      exact growth
    | val values =>
      dsimp only at run
      cases found : findCode location values middle.code with
      | none =>
        rw [found] at run
        cases run
        exact growth
      | some entry =>
        obtain ⟨bodyEnv, body⟩ := entry
        rw [found] at run
        dsimp only at run
        split at run
        · simp at run
          obtain ⟨_, rfl⟩ := run
          exact growth
        · have smaller : (decClock (ticks + 1) middle).clock < source.clock := by
            simp [decClock]
            omega
          have bodyGrowth :=
            bodyIH body (decClock (ticks + 1) middle) smaller bodyEnv result next run
          exact traceAdvance_trans growth
            (traceAdvance_trans
              (traceAdvance_same middle (decClock (ticks + 1) middle) rfl rfl) bodyGrowth)

/-- Evaluation and application advance their input oracle and install exactly
the oracle's code entries. This mutual result is Flapjack induction
infrastructure. -/
theorem evaluate_trace_advance {C F : Type} :
    (∀ expressions env (source next : State C F) result,
      evaluate expressions env source = (result, next) → TraceAdvance source next) ∧
    (∀ clock, AppTraceAdvanceBelow (C := C) (F := F) clock) := by
  have all : ∀ clock : Nat,
      (∀ source : State C F, source.clock = clock →
        ∀ location function args next result,
        evaluateApp location function args source = (result, next) →
          TraceAdvance source next) ∧
      (∀ weight expressions (source : State C F),
        source.clock = clock → expsWeight expressions = weight →
          EvaluateOracleAdvanceAt source expressions) := by
    intro clock
    induction clock using Nat.strongRecOn with
    | ind clock clockIH =>
      have appAll : ∀ source : State C F, source.clock = clock →
          ∀ location function args next result,
          evaluateApp location function args source = (result, next) →
            TraceAdvance source next := by
        intro source clockEq location function args next result run
        apply evaluateApp_oracleAdvance location function args source next result run
        · intro body env start final result smaller bodyRun
          exact (clockIH start.clock (by omega)).2 (expsWeight [body]) [body]
            start rfl rfl env result final bodyRun
        · intro location function args state final result smaller appRun
          exact (clockIH state.clock (by omega)).1 state rfl location function args
            final result appRun
      constructor
      · exact appAll
      · intro weight
        induction weight using Nat.strongRecOn with
        | ind weight weightIH =>
          have exprIH : ∀ expressions (state : State C F), state.clock ≤ clock →
              expsWeight expressions < weight →
              EvaluateOracleAdvanceAt state expressions := by
            intro expressions state clockLe weightLt
            rcases Nat.lt_or_eq_of_le clockLe with clockLt | clockEq
            · exact (clockIH state.clock clockLt).2 (expsWeight expressions)
                expressions state rfl rfl
            · exact weightIH (expsWeight expressions) weightLt expressions state clockEq rfl
          have appBound : AppTraceAdvanceBelow (C := C) (F := F) (clock + 1) := by
            intro location function args state final result smaller run
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ smaller) with clockLt | clockEq
            · exact (clockIH state.clock clockLt).1 state rfl location function args
                final result run
            · exact appAll state clockEq location function args final result run
          intro expressions source clockEq measure
          cases expressions with
          | nil => exact evaluate_nil_oracleAdvance source
          | cons first rest =>
            cases rest with
            | cons second tail =>
              apply evaluate_cons_oracleAdvance first second tail source
              · apply exprIH [first] source (by omega)
                simp only [expsWeight] at measure ⊢
                omega
              · intro state bound
                apply exprIH (second :: tail) state (by omega)
                simp only [expsWeight] at measure ⊢
                omega
            | nil =>
              cases first with
              | var trace index => exact evaluate_var_oracleAdvance trace index source
              | fn name location selected arity body =>
                exact evaluate_fn_oracleAdvance name location selected arity body
                  source
              | raise trace body =>
                apply evaluate_raise_oracleAdvance trace body source
                apply exprIH [body] source (by omega)
                simp only [expsWeight, expWeight] at measure ⊢
                omega
              | tick trace body =>
                apply evaluate_tick_oracleAdvance trace body source
                have bound : (decClock 1 source).clock ≤ clock := by
                  simp [decClock]
                  omega
                apply exprIH [body] (decClock 1 source) bound
                simp only [expsWeight, expWeight] at measure ⊢
                omega
              | call trace ticks location args =>
                apply evaluate_call_oracleAdvance trace ticks location args source
                · apply exprIH args source (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
                · intro body state smaller
                  exact (clockIH state.clock (by omega)).2 (expsWeight [body])
                    [body] state rfl rfl
              | «let» trace bindings body =>
                apply evaluate_let_oracleAdvance trace bindings body source
                · apply exprIH bindings source (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
                · intro state bound
                  apply exprIH [body] state (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
              | letrec names location selected functions body =>
                apply evaluate_letrec_oracleAdvance names location selected functions
                  body source
                apply exprIH [body] source (by omega)
                simp only [expsWeight, expWeight] at measure ⊢
                omega
              | handle trace body handler =>
                apply evaluate_handle_oracleAdvance trace body handler source
                · apply exprIH [body] source (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
                · intro state bound
                  apply exprIH [handler] state (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
              | ifThenElse trace condition yes no =>
                apply evaluate_if_oracleAdvance trace condition yes no source
                · apply exprIH [condition] source (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
                · intro state bound
                  apply exprIH [yes] state (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
                · intro state bound
                  apply exprIH [no] state (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
              | app trace location function args =>
                apply evaluate_app_oracleAdvance trace location function args source
                · apply exprIH args source (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
                · intro state bound
                  apply exprIH [function] state (by omega)
                  simp only [expsWeight, expWeight] at measure ⊢
                  omega
                · simpa [clockEq] using appBound
              | op trace op args =>
                have argsSmaller : expsWeight args < weight := by
                  have h := opWeight_gt trace op args
                  simp only [expsWeight] at measure
                  omega
                have argsIH := exprIH args source (by omega) argsSmaller
                have ordinary : ∀ op, op ≠ .install → op ≠ .thunkOp .forceThunk →
                    EvaluateOracleAdvanceAt source [.op trace op args] := by
                  intro op notInstall notForce
                  exact evaluate_ordinaryOp_oracleAdvance trace op args notInstall
                    notForce source argsIH
                cases op with
                | install =>
                  apply evaluate_install_oracleAdvance trace args source argsIH
                  intro program state smaller
                  exact (clockIH state.clock (by omega)).2 (expsWeight program)
                    program state rfl rfl
                | thunkOp operation =>
                  cases operation with
                  | forceThunk =>
                    apply evaluate_force_oracleAdvance trace args source argsIH
                    intro state bound
                    apply exprIH [appUnit (.var .none 0)] state (by omega)
                    have h := appUnit_var_weight
                    simp only [expsWeight, expWeight] at measure
                    simp only [appUnit, expsWeight, expWeight] at h ⊢
                    omega
                  | allocThunk mode => exact ordinary _ (by simp) (by simp)
                  | updateThunk mode => exact ordinary _ (by simp) (by simp)
                | label index => exact ordinary _ (by simp) (by simp)
                | ffi name => exact ordinary _ (by simp) (by simp)
                | intOp operation => exact ordinary _ (by simp) (by simp)
                | wordOp operation => exact ordinary _ (by simp) (by simp)
                | blockOp operation => exact ordinary _ (by simp) (by simp)
                | globOp operation => exact ordinary _ (by simp) (by simp)
                | memOp operation => exact ordinary _ (by simp) (by simp)
  constructor
  · intro expressions env source next result run
    exact (all source.clock).2 (expsWeight expressions) expressions source rfl rfl
      env result next run
  · intro clock location function args source next result smaller run
    exact (all source.clock).1 source rfl location function args next result run

/-- Oracle-shift hypotheses at clocks below a bound. -/
def AppOracleAdvanceBelow {C F : Type} (clock : Nat) : Prop :=
  ∀ (location : Option Nat) (function : Value) (args : List Value)
    (source next : State C F) (result : Result (List Value) Value),
    source.clock < clock → evaluateApp location function args source = (result, next) →
    OracleAdvance source.compileOracle next.compileOracle

/-- Every evaluation and application advances the input oracle by a finite
amount. -/
theorem evaluate_oracle_advance {C F : Type} :
    (∀ expressions env (source next : State C F) result,
      evaluate expressions env source = (result, next) →
        OracleAdvance source.compileOracle next.compileOracle) ∧
    (∀ clock, AppOracleAdvanceBelow (C := C) (F := F) clock) := by
  constructor
  · intro expressions env source next result run
    exact traceAdvance_oracle (evaluate_trace_advance.1 expressions env source next result run)
  · intro clock location function args source next result smaller run
    exact traceAdvance_oracle
      (evaluate_trace_advance.2 clock location function args source next result smaller run)

end Flapjack.Compiler.Backend.ClosSem
