module

public import Flapjack.Compiler.Backend.Semantics.ClosSem.Install
public import Flapjack.Compiler.Backend.Semantics.ClosSem.EvaluateClock
public import Flapjack.Compiler.Backend.Semantics.ClosProps.DecodeRelations
public import Flapjack.Compiler.Backend.Semantics.ClosProps.SimpleRelations
public import Flapjack.SemanticPrimitivesProps.ResultRelation
public import Mathlib.Data.List.Forall2

@[expose] public section

/-! Shared installation step of the proof-side Clos evaluator: the install
arguments are evaluated first, then the dynamically installed program runs on
the resulting state. This helper has no independent HOL declaration. -/
namespace Flapjack.Compiler.Backend.ClosProps
open ClosSem
open Flapjack.SemanticPrimitivesHOL (Result)

/-- All related installation payload lists yield related outcomes, for any
value and state relations and an install relation preserved by related
two-argument installations and type errors. Flapjack infrastructure shared by
the closure-simulation passes; no separate HOL declaration is claimed. -/
theorem install_related {C F : Type} {ValueRel : Value → Value → Prop}
    {StateRel : State C F → State C F → Prop}
    {InstallRel : (Result (List ClosLang.Exp) Value × State C F) →
      (Result (List ClosLang.Exp) Value × State C F) → Prop}
    (pair : ∀ (s t : State C F) (a b x y : Value),
      StateRel s t → ValueRel a x → ValueRel b y →
      InstallRel (doInstall [a, b] s) (doInstall [x, y] t))
    (typeError : ∀ (s t : State C F), StateRel s t →
      InstallRel (.err (.abort .typeError), s) (.err (.abort .typeError), t))
    (s t : State C F) (xs ys : List Value) (states : StateRel s t)
    (values : List.Forall₂ ValueRel xs ys) :
    InstallRel (doInstall xs s) (doInstall ys t) := by
  by_cases arity : xs.length = 2
  · cases values with
    | nil => simp at arity
    | @cons a x rest nextRest first tail =>
      cases tail with
      | nil => simp at arity
      | @cons b y rest nextRest second tail =>
        cases tail with
        | nil => exact pair s t a b x y states first second
        | cons third tail => simp at arity
  · have targetArity : ys.length ≠ 2 := by simpa [← values.length_eq] using arity
    have hx := doInstall_wrongArity xs s arity
    have hy := doInstall_wrongArity ys t targetArity
    rw [hx, hy]
    exact typeError s t states

/-- Installation preserves a state relation and produces related programs or
related exceptions, from the outcome relation's own clauses. Flapjack
infrastructure shared by the closure-simulation passes; no separate HOL
declaration is claimed. -/
theorem doInstallLemmaOf {C F : Type} {ValueRel : Value → Value → Prop}
    {StateRel : State C F → State C F → Prop}
    {CodeRel : List ClosLang.Exp → List ClosLang.Exp → Prop}
    {InstallRel : (Result (List ClosLang.Exp) Value × State C F) →
      (Result (List ClosLang.Exp) Value × State C F) → Prop}
    (rel : ∀ (r1 r2 : Result (List ClosLang.Exp) Value) (s t : State C F),
      InstallRel (r1, s) (r2, t) ↔
        match r1, r2 with
        | .err e, .err f => Flapjack.SemanticPrimitivesProps.excRel ValueRel e f ∧ StateRel s t
        | .val xs, .val ys => xs ≠ [] ∧ CodeRel xs ys ∧ StateRel s t
        | _, _ => False)
    (s t : State C F) (xs ys : List Value)
    (both : InstallRel (doInstall xs s) (doInstall ys t)) :
    match doInstall xs s with
    | (.err err1, s1) => ∃ err2 t1, doInstall ys t = (.err err2, t1) ∧
        Flapjack.SemanticPrimitivesProps.excRel ValueRel err1 err2 ∧ StateRel s1 t1
    | (.val exps1, s1) => ∃ exps2 t1, StateRel s1 t1 ∧ exps1 ≠ [] ∧ CodeRel exps1 exps2 ∧
        doInstall ys t = (.val exps2, t1) := by
  cases sourceRun : doInstall xs s with
  | mk sourceResult sourceNext =>
    cases targetRun : doInstall ys t with
    | mk targetResult targetNext =>
      rw [sourceRun, targetRun] at both
      rw [rel] at both
      cases sourceResult with
      | err error =>
        cases targetResult with
        | val values => exact both.elim
        | err targetError =>
          exact ⟨targetError, targetNext, rfl, both.1, both.2⟩
      | val program =>
        cases targetResult with
        | err error => exact both.elim
        | val targetProgram =>
          exact ⟨targetProgram, targetNext, both.2.2, both.1, both.2.1, rfl⟩

/-- Installation continuation factored out of the install equation: install
the evaluated values, run the installed program, and return its last value. -/
noncomputable def runInstalled {C F : Type} (values : List Value) (state : State C F) :
    EvalResult C F :=
  match doInstall values state with
  | (.err error, next) => (.err error, next)
  | (.val program, next) =>
    let (result, last) := evaluate program [] next
    match result with
    | .err error => (.err error, last)
    | .val values => (.val [@Flapjack.holLast Value ⟨unitValue⟩ values], last)

/-- Unfold the install operation at its argument evaluation boundary. -/
theorem evaluate_install_eq {C F : Type} (trace : BackendCommon.Tra) (args : List ClosLang.Exp)
    (env : List Value) (state : State C F) :
    evaluate [.op trace .install args] env state =
      match evaluate args env state with
      | (.err error, next) => (.err error, next)
      | (.val values, next) => runInstalled values.reverse next := by
  rw [evaluate, fixClock_evaluate]
  cases evaluated : evaluate args env state with
  | mk result next =>
    cases result with
    | err error => rfl
    | val values =>
      dsimp only
      unfold runInstalled
      split <;> simp_all
      split <;> simp_all
      rfl

/-- The post-install state: installed code, shifted oracle, one less clock. -/
private def installNext {C F : Type} (state : State C F)
    (auxiliary : List (Nat × Nat × ClosLang.Exp)) : State C F :=
  let shifted := { state with code := state.code.updateListEq auxiliary }
  let newOracle := Flapjack.holShiftSeq 1 state.compileOracle
  { shifted with compileOracle := newOracle, clock := state.clock - 1 }

/-- Empty install code leaves the canonical code map unchanged. -/
private theorem updateListEq_nil {α β : Type} [DecidableEq α] (map : HolFiniteMapExact α β) :
    map.updateListEq [] = map := by
  cases map
  rfl

/-- A two-element install whose first argument does not decode to bytes fails
    with a type error and leaves the state unchanged. -/
private theorem doInstall_bytes_none {C F : Type} (a b : Value) (state : State C F)
    (hbytes : valueToBytes a = none) :
    doInstall [a, b] state = (.err (.abort .typeError), state) := by
  classical
  unfold doInstall
  simp [hbytes]

/-- A two-element install whose second argument does not decode to words fails
    with a type error and leaves the state unchanged. -/
private theorem doInstall_words_none {C F : Type} (a b : Value) (state : State C F)
    (bytes : List (BitVec 8))
    (hbytes : valueToBytes a = some bytes) (hwords : valueToWords b = none) :
    doInstall [a, b] state = (.err (.abort .typeError), state) := by
  classical
  unfold doInstall
  simp [hbytes, hwords]

section InstallClassical

open Classical

/-- A two-element install with both decoders succeeding and an empty auxiliary
    code list, spelled out. -/
private theorem doInstall_two {C F : Type} (a b : Value) (state : State C F)
    (bytes : List (BitVec 8)) (words : List (BitVec 64))
    (hbytes : valueToBytes a = some bytes) (hwords : valueToWords b = some words)
    (auxNil : (state.compileOracle 0).2.2 = []) :
    doInstall [a, b] state =
      let config := (state.compileOracle 0).1
      let expressions := (state.compileOracle 0).2.1
      let newOracle := Flapjack.holShiftSeq 1 state.compileOracle
      match state.compile config (expressions, []) with
      | some (compiledBytes, compiledWords, nextConfig) =>
        if bytes = compiledBytes ∧ words = compiledWords ∧
            (newOracle 0).1 = nextConfig ∧ expressions ≠ [] then
          if state.clock = 0 then (.err (.abort .timeoutError), installNext state [])
          else (.val expressions, installNext state [])
        else (.err (.abort .typeError), state)
      | none => (.err (.abort .typeError), state) := by
  classical
  unfold doInstall
  simp [hbytes, hwords, auxNil, installNext, updateListEq_nil]
  rfl

end InstallClassical

/-- Original `simple_val_rel_do_install` (`closPropsScript.sml`): installation
    either fails identically on both sides or preserves both relations. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "simple_val_rel_do_install"
  (fmap_as_finite_support := [refs, code])]
theorem simpleValRel_doInstall {C F : Type} (comp : Program → Program)
    (vr : Value → Value → Prop) (sr : State C F → State C F → Prop)
    (cr : List ClosLang.Exp → List ClosLang.Exp → Prop)
    (s t : State C F) (xs ys : List Value)
    (h : simpleValRel vr ∧ simpleCompileStateRel vr sr comp cr)
    (related : sr s t ∧ List.Forall₂ vr xs ys) :
    (match doInstall xs s with
     | (.err err1, s1) =>
        ∃ err2 t1, doInstall ys t = (.err err2, t1) ∧
          Flapjack.SemanticPrimitivesProps.excRel vr err1 err2 ∧ sr s1 t1
     | (.val exps1, s1) =>
        ∃ exps2 t1, sr s1 t1 ∧ exps1 ≠ [] ∧ cr exps1 exps2 ∧
          doInstall ys t = (.val exps2, t1)) := by
  classical
  obtain ⟨simple, compileRel⟩ := h
  obtain ⟨srt, rel⟩ := related
  let InstallRel : (Result (List ClosLang.Exp) Value × State C F) →
      (Result (List ClosLang.Exp) Value × State C F) → Prop :=
    fun r1 r2 =>
      match r1.1, r2.1 with
      | .err e, .err f =>
        Flapjack.SemanticPrimitivesProps.excRel vr e f ∧ sr r1.2 r2.2
      | .val xs, .val ys => xs ≠ [] ∧ cr xs ys ∧ sr r1.2 r2.2
      | _, _ => False
  have relIff : ∀ (r1 r2 : Result (List ClosLang.Exp) Value) (s t : State C F),
      InstallRel (r1, s) (r2, t) ↔
        match r1, r2 with
        | .err e, .err f => Flapjack.SemanticPrimitivesProps.excRel vr e f ∧ sr s t
        | .val xs, .val ys => xs ≠ [] ∧ cr xs ys ∧ sr s t
        | _, _ => False := by
    intro r1 r2 s t
    simp only [InstallRel]
  refine doInstallLemmaOf (ValueRel := vr) (StateRel := sr) (CodeRel := cr)
    (InstallRel := InstallRel) relIff s t xs ys ?_
  refine install_related (ValueRel := vr) (StateRel := sr) (InstallRel := InstallRel)
    ?_ ?_ s t xs ys srt rel
  · intro s t a b x y srt va vb
    have bytesEq : valueToBytes a = valueToBytes x :=
      simpleValRel_valueToBytes vr a x ⟨simple, va⟩
    have wordsEq : valueToWords b = valueToWords y :=
      simpleValRel_valueToWords b y vr ⟨simple, vb⟩
    obtain ⟨clockEq, compileEq, oracleEq, crClause, auxClause, shiftClause⟩ :=
      compileRel.2 s t srt
    have auxNilS : (s.compileOracle 0).2.2 = [] := auxClause 0
    obtain ⟨compNil, expsLen, crExps⟩ :=
      crClause 0 _ _ (s.compileOracle 0).2.1 (s.compileOracle 0).2.2 rfl rfl
    have tOracle : t.compileOracle 0 = ((s.compileOracle 0).1, comp ((s.compileOracle 0).2)) := by
      have h := congrFun oracleEq 0
      simpa [Function.comp_def, Flapjack.Compiler.Backend.BackendProps.pureCo] using h
    have auxNilT : (t.compileOracle 0).2.2 = [] := by
      rw [tOracle]
      exact compNil
    have hcomp : comp ((s.compileOracle 0).2) = ((comp ((s.compileOracle 0).2)).1, []) := by
      rw [← compNil]
    have hpair : (s.compileOracle 0).2 = ((s.compileOracle 0).2.1, []) := by
      rw [← auxNilS]
    have compileAgree :
        s.compile (s.compileOracle 0).1 ((s.compileOracle 0).2.1, [])
          = t.compile (s.compileOracle 0).1 ((comp ((s.compileOracle 0).2)).1, []) := by
      have h := congrFun (congrFun compileEq (s.compileOracle 0).1) (s.compileOracle 0).2
      simp only [Flapjack.Compiler.Backend.BackendProps.pureCc] at h
      have h' : s.compile (s.compileOracle 0).1 ((s.compileOracle 0).2.1, [])
          = t.compile (s.compileOracle 0).1 (comp ((s.compileOracle 0).2)) := by
        rw [← hpair]
        exact h
      rw [hcomp] at h'
      exact h'
    have shiftAgree : (Flapjack.holShiftSeq 1 s.compileOracle 0).1
        = (Flapjack.holShiftSeq 1 t.compileOracle 0).1 := by
      have h := congrFun oracleEq 1
      simp only [Function.comp_def] at h
      simp only [Flapjack.holShiftSeq, Nat.zero_add]
      rw [h]
      simp [Flapjack.Compiler.Backend.BackendProps.pureCo]
    cases hb : valueToBytes a with
    | none =>
      have hx : valueToBytes x = none := by
        rw [← bytesEq]
        exact hb
      rw [doInstall_bytes_none a b s hb, doInstall_bytes_none x y t hx]
      exact ⟨rfl, srt⟩
    | some bytes =>
      have hx : valueToBytes x = some bytes := by
        rw [← bytesEq]
        exact hb
      cases hw : valueToWords b with
      | none =>
        have hy : valueToWords y = none := by
          rw [← wordsEq]
          exact hw
        rw [doInstall_words_none a b s bytes hb hw, doInstall_words_none x y t bytes hx hy]
        exact ⟨rfl, srt⟩
      | some words =>
        have hy : valueToWords y = some words := by
          rw [← wordsEq]
          exact hw
        rw [doInstall_two a b s bytes words hb hw auxNilS,
          doInstall_two x y t bytes words hx hy auxNilT]
        simp only [InstallRel]
        rw [tOracle, compileAgree]
        cases hrun : t.compile (s.compileOracle 0).1 ((comp ((s.compileOracle 0).2)).1, []) with
        | none =>
          dsimp only
          exact ⟨rfl, srt⟩
        | some compiled =>
          obtain ⟨compiledBytes, compiledWords, nextConfig⟩ := compiled
          dsimp only
          have condIff : (bytes = compiledBytes ∧ words = compiledWords ∧
              (Flapjack.holShiftSeq 1 s.compileOracle 0).1 = nextConfig ∧
              (s.compileOracle 0).2.1 ≠ []) ↔
            (bytes = compiledBytes ∧ words = compiledWords ∧
              (Flapjack.holShiftSeq 1 t.compileOracle 0).1 = nextConfig ∧
              (comp ((s.compileOracle 0).2)).1 ≠ []) := by
            have lenIff : (s.compileOracle 0).2.1 = [] ↔
                ((comp ((s.compileOracle 0).2)).1 = []) := by
              rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, expsLen]
            constructor
            · intro h
              exact ⟨h.1, h.2.1, shiftAgree ▸ h.2.2.1,
                fun hc => h.2.2.2 (lenIff.mpr hc)⟩
            · intro h
              exact ⟨h.1, h.2.1, shiftAgree.symm ▸ h.2.2.1,
                fun hc => h.2.2.2 (lenIff.mp hc)⟩
          have stateEqS : installNext s [] = compileRelShiftState s (s.clock - 1) := by
            simp only [installNext, compileRelShiftState, updateListEq_nil]
          have stateEqT : installNext t [] = compileRelShiftState t (t.clock - 1) := by
            simp only [installNext, compileRelShiftState, updateListEq_nil]
          by_cases cond : bytes = compiledBytes ∧ words = compiledWords ∧
              (Flapjack.holShiftSeq 1 t.compileOracle 0).1 = nextConfig ∧
              (comp ((s.compileOracle 0).2)).1 ≠ []
          · have condS := condIff.mpr cond
            rw [ite_eq_left condS, ite_eq_left cond]
            have clockIff : (s.clock = 0) ↔ (t.clock = 0) := by rw [clockEq]
            by_cases zero : s.clock = 0
            · have zeroT : t.clock = 0 := clockIff.mp zero
              rw [ite_eq_left zero, ite_eq_left zeroT]
              refine ⟨rfl, ?_⟩
              rw [stateEqS, stateEqT, clockEq]
              exact shiftClause (s.clock - 1)
            · have zeroT : ¬ t.clock = 0 := fun h0 => zero (clockIff.mpr h0)
              rw [ite_eq_right zero, ite_eq_right zeroT]
              refine ⟨condS.2.2.2, crExps, ?_⟩
              rw [stateEqS, stateEqT, clockEq]
              exact shiftClause (s.clock - 1)
          · have condS : ¬ (bytes = compiledBytes ∧ words = compiledWords ∧
                (Flapjack.holShiftSeq 1 s.compileOracle 0).1 = nextConfig ∧
                (s.compileOracle 0).2.1 ≠ []) := fun hc => cond (condIff.mp hc)
            rw [ite_eq_right condS, ite_eq_right cond]
            exact ⟨rfl, srt⟩
  · intro s t srt
    exact ⟨rfl, srt⟩

end Flapjack.Compiler.Backend.ClosProps

namespace Flapjack.Compiler.Backend.ClosProps.InstallStepPort

open ClosSem

/-- Closure states use the canonical finite-map codec. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : StateBroad C F, (State.ofBroad s).toBroad = s) ∧
      (∀ s : State C F, State.ofBroad s.toBroad = s) :=
  ClosSem.holFmapAsFiniteSupportWitness

end Flapjack.Compiler.Backend.ClosProps.InstallStepPort
