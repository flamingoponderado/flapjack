module

public import Flapjack.Pancake.Semantics.PanItree.EquivMrec
public import Flapjack.Pancake.Semantics.PanSem.EvaluateInd
public import Flapjack.EvaluateProps

@[expose] public section

/-!
# `evaluate_mrec_FUNPOW_Ret_io_events`: evaluation is a finite `mrec` run

HOL `pan_itreeEquivProofScript.sml:1698`.  When the functional evaluator
`evaluate` of a program returns `(res, t)` from `ext s k ffi` and the FFI
event list is unchanged, the interaction-tree semantics `mrec_sem prog s` is a
finite run of `Tau` steps ending in the `Ret` answer `INR (res, bst t)`.

This is the reverse of `mrec_FUNPOW_Ret_evaluate` (`EquivMrec.lean`): there
the tree equation is the hypothesis and the evaluator the conclusion; here the
evaluator is the hypothesis.  HOL proves it by `recInduct evaluate_ind`; the
Lean port is the same structural induction, using `evaluateIndHOL`
(`PanSem/EvaluateInd.lean`), with one helper per `progHOL` constructor.

The predicate `MrecFunpowRetP` collects the four `ext`/FFI hypotheses and the
existential `n`.  Each `Ret`-answer arm (`skip`, `annot`, `break`, `continue`,
`tick`, `assign`, `primitive`, `store*`, `return`, `raise`, `shMem*`,
`extCall`, and the `Error` branches of the recursive arms) takes `n = 0`: the
tree is already the answer.  The recursive arms (`dec`, `seq`, `ite`, `while`,
`call`, `decCall`) compose the inductive hypothesis with the `Tau` arithmetic
of `holBind`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

/-- The induction predicate of `evaluate_mrec_FUNPOW_Ret_io_events`: from an
    evaluation `evaluate (p, s0) = (res, t)` at `s0 = ext s k ffi` with an
    unchanged FFI event list, `mrec_sem p s` is a finite `Tau` run to
    `Ret (INR (res, bst t))`.  `β` is HOL's independent `ptree` answer type. -/
private def MrecFunpowRetP {width : Nat} {σ : Type} [NeZero width] (β : Type) :
    ProgHOL width × PanSemStateFiniteExact width σ → Prop :=
  fun ps =>
    ∀ (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
      (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ),
      PanSemStateFiniteExact.evaluateHOLFiniteState ps.2 ps.1 = (res, t) →
      ps.2 = extHOL s k ffi →
      t.ffi.ioEvents = ffi.ioEvents →
      (∀ fe, res ≠ some (.finalFfi fe)) →
      res ≠ some .timeOut →
      ∃ n, hProgMrec (β := β) ps.1 s = (tau^[n]) (ret (.inr (res, bstHOL t)))

/-- The `skip` arm: `skip` answers `none` and keeps the state, so `n = 0`. -/
private theorem mrecFunpowRetP_skip {width : Nat} {σ β : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.skip, s) := by
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_skip] at hEval
  have hres := (Prod.mk.inj hEval).1
  have ht := (Prod.mk.inj hEval).2
  subst hres
  rw [← ht]
  have hbst := (holBstExtId s' k ffi s'.locals s'.memory k ffi).1
  rw [← hExt] at hbst
  refine ⟨0, ?_⟩
  rw [Function.iterate_zero_apply]
  rw [hbst]
  simp only [hProgMrec, hProg, holMrec_simps_ret]

/-- The `annot` arm: `annot` answers `none` and keeps the state, so `n = 0`. -/
private theorem mrecFunpowRetP_annot {width : Nat} {σ β : Type} [NeZero width]
    (tag text : MlS) (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.annot tag text, s) := by
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_annot] at hEval
  have hres := (Prod.mk.inj hEval).1
  have ht := (Prod.mk.inj hEval).2
  subst hres
  rw [← ht]
  have hbst := (holBstExtId s' k ffi s'.locals s'.memory k ffi).1
  rw [← hExt] at hbst
  refine ⟨0, ?_⟩
  rw [Function.iterate_zero_apply]
  rw [hbst]
  simp only [hProgMrec, hProg, holMrec_simps_ret]

/-- The `break` arm: `break` answers `some .break` and keeps the state, so
    `n = 0`. -/
private theorem mrecFunpowRetP_break {width : Nat} {σ β : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.break, s) := by
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_break] at hEval
  have hres := (Prod.mk.inj hEval).1
  have ht := (Prod.mk.inj hEval).2
  subst hres
  rw [← ht]
  have hbst := (holBstExtId s' k ffi s'.locals s'.memory k ffi).1
  rw [← hExt] at hbst
  refine ⟨0, ?_⟩
  rw [Function.iterate_zero_apply]
  rw [hbst]
  simp only [hProgMrec, hProg, holMrec_simps_ret]

/-- The `continue` arm: `continue` answers `some .continue` and keeps the
    state, so `n = 0`. -/
private theorem mrecFunpowRetP_continue {width : Nat} {σ β : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.continue, s) := by
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_continue] at hEval
  have hres := (Prod.mk.inj hEval).1
  have ht := (Prod.mk.inj hEval).2
  subst hres
  rw [← ht]
  have hbst := (holBstExtId s' k ffi s'.locals s'.memory k ffi).1
  rw [← hExt] at hbst
  refine ⟨0, ?_⟩
  rw [Function.iterate_zero_apply]
  rw [hbst]
  simp only [hProgMrec, hProg, holMrec_simps_ret]

/-- The `tick` arm: with a positive clock `tick` answers `none` and decreases
    the clock; the `timeOut` branch is excluded by hypothesis, so `n = 0`. -/
private theorem mrecFunpowRetP_tick {width : Nat} {σ β : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.tick, s) := by
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_tick] at hEval
  by_cases hclock : s.clock = 0
  · rw [if_pos hclock] at hEval
    have hres := (Prod.mk.inj hEval).1
    exact absurd hres.symm hTimeout
  · rw [if_neg hclock] at hEval
    have hres := (Prod.mk.inj hEval).1
    have ht := (Prod.mk.inj hEval).2
    subst hres
    rw [← ht]
    have hbst := (holBstExtId s' k ffi s'.locals s'.memory k ffi).2.2.2.2.2
    rw [← hExt] at hbst
    refine ⟨0, ?_⟩
    rw [Function.iterate_zero_apply]
    rw [hbst]
    simp only [hProgMrec, hProg, holMrec_simps_ret]

/-! ### Forward-direction bridges

The evaluator's `eval` on an `ext`-built state is the handler's `bstate`
evaluator (`evalHOLFiniteExtClassical` in `EquivMrec`), and
`is_valid_value`/`set_kvar` commute with `ext` (`isValidValueExt`,
`setKvarExt` in `EquivMrec`).  Those helpers are public, so the arms below
reuse them directly. -/

/-- The `assign` arm: evaluate the expression once; on `none` or an invalid
    destination answer `Error`, on a valid one update the variable.  Every
    branch answers a bare `Ret`, so `n = 0`. -/
private theorem mrecFunpowRetP_assign {width : Nat} {σ β : Type} [NeZero width]
    (kind : VarKind) (name : MlS) (expression : ExpHOL width)
    (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.assign kind name expression, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_assign] at hEval
  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact] at hEval
  rw [evalHOLFiniteExtClassical s' k ffi expression] at hEval
  cases hval : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) expression with
  | none =>
      simp only [hval] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecAssign (β := β) kind name expression s']
      simp only [hval]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some value =>
      simp only [hval] at hEval
      rw [isValidValueExt s' k ffi kind name value] at hEval
      cases hvalid : isValidValueBState s' kind name value with
      | true =>
          simp only [hvalid, ite_true] at hEval
          rw [setKvarExt s' k ffi kind name value] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecAssign (β := β) kind name expression s']
          simp only [hval, hvalid, ite_true]
          rw [(holBstExtId (setKvarBState kind name value s') k ffi
            (setKvarBState kind name value s').locals
            (setKvarBState kind name value s').memory k ffi).1]
      | false =>
          simp only [hvalid, Bool.false_eq_true, ite_false] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecAssign (β := β) kind name expression s']
          simp only [hval, hvalid, Bool.false_eq_true, ite_false]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- The `return` arm: evaluate the value; if it is small enough the program
    finishes with `Return value` and empty locals, otherwise `Error`.  Both
    answers are bare `Ret`s, so `n = 0`. -/
private theorem mrecFunpowRetP_return {width : Nat} {σ β : Type} [NeZero width]
    (expression : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.return expression, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_return] at hEval
  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact] at hEval
  rw [evalHOLFiniteExtClassical s' k ffi expression] at hEval
  cases hval : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) expression with
  | none =>
      simp only [hval] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecReturn (β := β) expression s']
      simp only [hval]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some value =>
      simp only [hval] at hEval
      rw [show (extHOL s' k ffi).structs = s'.structs from rfl] at hEval
      by_cases hsize : Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL
          s'.structs (shapeOfHOLExact value) ≤ 32
      · rw [if_pos hsize] at hEval
        have hres := (Prod.mk.inj hEval).1
        have ht := (Prod.mk.inj hEval).2
        subst hres
        rw [← ht]
        refine ⟨0, ?_⟩
        rw [Function.iterate_zero_apply]
        rw [holMrecReturn (β := β) expression s']
        simp only [hval]
        rw [if_pos hsize]
        rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).2.2.2.2.1]
      · rw [if_neg hsize] at hEval
        have hres := (Prod.mk.inj hEval).1
        have ht := (Prod.mk.inj hEval).2
        subst hres
        rw [← ht]
        refine ⟨0, ?_⟩
        rw [Function.iterate_zero_apply]
        rw [holMrecReturn (β := β) expression s']
        simp only [hval]
        rw [if_neg hsize]
        rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- The `raise` arm: look up the exception shape, evaluate the value, and when
    the shapes match and the value is small enough finish with `Exception`.
    Every branch answers a bare `Ret`, so `n = 0`. -/
private theorem mrecFunpowRetP_raise {width : Nat} {σ β : Type} [NeZero width]
    (exceptionId : MlS) (expression : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.raise exceptionId expression, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [evaluateHOLFiniteState_eq_evaluate_def] at hEval
  dsimp only at hEval
  rw [eshapesExt s' k ffi] at hEval
  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact] at hEval
  rw [evalHOLFiniteExtClassical s' k ffi expression] at hEval
  rw [structsExt s' k ffi] at hEval
  cases hl : s'.eshapes.lookup exceptionId with
  | none =>
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecRaise (β := β) exceptionId expression s']
      simp only [hl]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some shape =>
      cases hv : @evalBStateHOLFinite width ‹NeZero width› s'
          (fun a => Classical.propDecidable (s'.memaddrs a)) expression with
      | none =>
          simp only [hl, hv] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecRaise (β := β) exceptionId expression s']
          simp only [hl, hv]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | some value =>
          simp only [hl, hv] at hEval
          by_cases hp : shapeOfHOLExact value = shape ∧
              sizeOfShapeWithContextHOL s'.structs (shapeOfHOLExact value) ≤ 32
          · rw [if_pos hp] at hEval
            have hres := (Prod.mk.inj hEval).1
            have ht := (Prod.mk.inj hEval).2
            subst hres
            rw [← ht]
            refine ⟨0, ?_⟩
            rw [Function.iterate_zero_apply]
            rw [holMrecRaise (β := β) exceptionId expression s']
            simp only [hl, hv]
            rw [if_pos ((raiseConditionIff value shape s'.structs).mpr hp)]
            rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).2.2.2.2.1]
          · rw [if_neg hp] at hEval
            have hres := (Prod.mk.inj hEval).1
            have ht := (Prod.mk.inj hEval).2
            subst hres
            rw [← ht]
            refine ⟨0, ?_⟩
            rw [Function.iterate_zero_apply]
            rw [holMrecRaise (β := β) exceptionId expression s']
            simp only [hl, hv]
            rw [if_neg (fun hb => hp ((raiseConditionIff value shape s'.structs).mp hb))]
            rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- The `primitive` arm: evaluate the arguments, run `pan_primop`, and when the
    destination is valid update the local, otherwise `Error`.  Every branch
    answers a bare `Ret`, so `n = 0`. -/
private theorem mrecFunpowRetP_primitive {width : Nat} {σ β : Type} [NeZero width]
    (name : MlS) (operation : PrimOp) (arguments : List (ExpHOL width))
    (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.primitive name operation arguments, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_primitive] at hEval
  rw [evalListExtClassical s' k ffi arguments] at hEval
  cases hv : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) e) with
  | none =>
      simp only [hv] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecPrimitive (β := β) name operation arguments s']
      simp only [hv]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some values =>
      simp only [hv] at hEval
      cases hprim : panPrimopHOLExact operation values with
      | none =>
          simp only [hprim] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecPrimitive (β := β) name operation arguments s']
          simp only [hv, hprim]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | some value =>
          simp only [hprim] at hEval
          rw [isValidValueExt s' k ffi .local name value] at hEval
          cases hvalid : isValidValueBState s' .local name value with
          | true =>
              simp only [hvalid, ite_true] at hEval
              rw [setVarExt s' k ffi name value] at hEval
              have hres := (Prod.mk.inj hEval).1
              have ht := (Prod.mk.inj hEval).2
              subst hres
              rw [← ht]
              refine ⟨0, ?_⟩
              rw [Function.iterate_zero_apply]
              rw [holMrecPrimitive (β := β) name operation arguments s']
              simp only [hv, hprim, hvalid, ite_true]
              rw [(holBstExtId (setVarBState name value s') k ffi
                (setVarBState name value s').locals
                (setVarBState name value s').memory k ffi).1]
          | false =>
              simp only [hvalid, Bool.false_eq_true, ite_false] at hEval
              have hres := (Prod.mk.inj hEval).1
              have ht := (Prod.mk.inj hEval).2
              subst hres
              rw [← ht]
              refine ⟨0, ?_⟩
              rw [Function.iterate_zero_apply]
              rw [holMrecPrimitive (β := β) name operation arguments s']
              simp only [hv, hprim, hvalid,
                Bool.false_eq_true, ite_false]
              rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- The `store` arm: the destination must be a word and the source a word;
    a successful write updates memory, every other case answers `Error`, and
    no case touches the FFI event list, so `n = 0`. -/
private theorem mrecFunpowRetP_store {width : Nat} {σ β : Type} [NeZero width]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.store destination source, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_store] at hEval
  rw [evalExtClassicalMemaddrs s' k ffi destination] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) destination with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecStore (β := β) destination source s']
      simp only [hd]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some d =>
      cases d with
      | val v =>
          cases v with
          | word address =>
              rw [evalExtClassicalMemaddrs s' k ffi source] at hEval
              cases hs : @evalBStateHOLFinite width ‹NeZero width› s'
                  (fun a => Classical.propDecidable (s'.memaddrs a)) source with
              | none =>
                  simp only [hd, hs] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  refine ⟨0, ?_⟩
                  rw [Function.iterate_zero_apply]
                  rw [holMrecStore (β := β) destination source s']
                  simp only [hd, hs]
                  rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
              | some value =>
                  simp only [hd, hs] at hEval
                  rw [memStoresExt s' k ffi address (flattenHOL value)] at hEval
                  cases hm : @panMemStoresHOL width ‹NeZero width› address
                      (flattenHOL value) s'.memaddrs
                      (fun a => Classical.propDecidable (s'.memaddrs a)) s'.memory with
                  | none =>
                      simp only [hm] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [holMrecStore (β := β) destination source s']
                      simp only [hd, hs, hm]
                      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                  | some memory =>
                      simp only [hm] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      have ht' : t = { extHOL s' k ffi with memory := memory } := ht.symm
                      rw [ht']
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [holMrecStore (β := β) destination source s']
                      simp only [hd, hs, hm]
                      rw [(holBstExtId s' k ffi s'.locals memory k ffi).2.2.2.1]
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecStore (β := β) destination source s']
          simp only [hd]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | nStruct name fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecStore (β := β) destination source s']
          simp only [hd]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- The `store32` arm: destination and source must be words; the low 32 bits
    are written as one word, every other case answers `Error`. -/
private theorem mrecFunpowRetP_store32 {width : Nat} {σ β : Type} [NeZero width]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.store32 destination source, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_store32] at hEval
  rw [evalExtClassicalMemaddrs s' k ffi destination] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) destination with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecStore32 (β := β) destination source s']
      simp only [hd]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some d =>
      cases d with
      | val v =>
          cases v with
          | word address =>
              rw [evalExtClassicalMemaddrs s' k ffi source] at hEval
              cases hs : @evalBStateHOLFinite width ‹NeZero width› s'
                  (fun a => Classical.propDecidable (s'.memaddrs a)) source with
              | none =>
                  simp only [hd, hs] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  refine ⟨0, ?_⟩
                  rw [Function.iterate_zero_apply]
                  rw [holMrecStore32 (β := β) destination source s']
                  simp only [hd, hs]
                  rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
              | some value =>
                  simp only [hd, hs] at hEval
                  cases value with
                  | val v2 =>
                      cases v2 with
                      | word bits =>
                          dsimp only at hEval
                          rw [memStore32Ext s' k ffi address
                            (BitVec.ofNat 32 bits.toNat)] at hEval
                          cases hm : @panMemStore32HOL width ‹NeZero width› s'.memory
                              s'.memaddrs
                              (fun a => Classical.propDecidable (s'.memaddrs a))
                              s'.be address (BitVec.ofNat 32 bits.toNat) with
                          | none =>
                              simp only [hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              subst hres
                              rw [← ht]
                              refine ⟨0, ?_⟩
                              rw [Function.iterate_zero_apply]
                              rw [holMrecStore32 (β := β) destination source s']
                              simp only [hd, hs, hm]
                              rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                          | some memory =>
                              simp only [hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              subst hres
                              have ht' : t = { extHOL s' k ffi with memory := memory } :=
                                ht.symm
                              rw [ht']
                              refine ⟨0, ?_⟩
                              rw [Function.iterate_zero_apply]
                              rw [holMrecStore32 (β := β) destination source s']
                              simp only [hd, hs, hm]
                              rw [(holBstExtId s' k ffi s'.locals memory k ffi).2.2.2.1]
                  | rStruct fields =>
                      dsimp only at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [holMrecStore32 (β := β) destination source s']
                      simp only [hd, hs]
                      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                  | nStruct name fields =>
                      dsimp only at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [holMrecStore32 (β := β) destination source s']
                      simp only [hd, hs]
                      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecStore32 (β := β) destination source s']
          simp only [hd]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | nStruct name fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecStore32 (β := β) destination source s']
          simp only [hd]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- The `storeByte` arm: as `store32`, but a single byte (`word8`). -/
private theorem mrecFunpowRetP_storeByte {width : Nat} {σ β : Type} [NeZero width]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β (.storeByte destination source, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte] at hEval
  rw [evalExtClassicalMemaddrs s' k ffi destination] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) destination with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecStoreByte (β := β) destination source s']
      simp only [hd]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some d =>
      cases d with
      | val v =>
          cases v with
          | word address =>
              rw [evalExtClassicalMemaddrs s' k ffi source] at hEval
              cases hs : @evalBStateHOLFinite width ‹NeZero width› s'
                  (fun a => Classical.propDecidable (s'.memaddrs a)) source with
              | none =>
                  simp only [hd, hs] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  refine ⟨0, ?_⟩
                  rw [Function.iterate_zero_apply]
                  rw [holMrecStoreByte (β := β) destination source s']
                  simp only [hd, hs]
                  rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
              | some value =>
                  simp only [hd, hs] at hEval
                  cases value with
                  | val v2 =>
                      cases v2 with
                      | word bits =>
                          dsimp only at hEval
                          rw [memStoreByteExt s' k ffi address
                            (BitVec.ofNat 8 bits.toNat)] at hEval
                          cases hm : @panMemStoreByteWord8HOL width ‹NeZero width›
                              s'.memory s'.memaddrs
                              (fun a => Classical.propDecidable (s'.memaddrs a))
                              s'.be address (BitVec.ofNat 8 bits.toNat) with
                          | none =>
                              simp only [hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              subst hres
                              rw [← ht]
                              refine ⟨0, ?_⟩
                              rw [Function.iterate_zero_apply]
                              rw [holMrecStoreByte (β := β) destination source s']
                              simp only [hd, hs, hm]
                              rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                          | some memory =>
                              simp only [hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              subst hres
                              have ht' : t = { extHOL s' k ffi with memory := memory } :=
                                ht.symm
                              rw [ht']
                              refine ⟨0, ?_⟩
                              rw [Function.iterate_zero_apply]
                              rw [holMrecStoreByte (β := β) destination source s']
                              simp only [hd, hs, hm]
                              rw [(holBstExtId s' k ffi s'.locals memory k ffi).2.2.2.1]
                  | rStruct fields =>
                      dsimp only at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [holMrecStoreByte (β := β) destination source s']
                      simp only [hd, hs]
                      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                  | nStruct name fields =>
                      dsimp only at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [holMrecStoreByte (β := β) destination source s']
                      simp only [hd, hs]
                      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecStoreByte (β := β) destination source s']
          simp only [hd]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | nStruct name fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecStoreByte (β := β) destination source s']
          simp only [hd]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- Flapjack-specific generalisation of `holMrecDec` to an arbitrary answer type
    `β`.  The tagged rendering fixes the *inner* mrec at the handler's answer
    type: `hProgDec`'s `vis` seed is `rh (body, …)`, i.e.
    `hProg (β := HolFfiOutcome ⊕ List (BitVec 8))`, so only the outermost
    program sits at the caller's `β`.  `evaluate_mrec_FUNPOW_Ret_io_events`
    keeps HOL's independent `ptree` answer type, which is exactly this outer
    `β`.  The shape test is written in the evaluator's argument order;
    `shapeEqHOL_comm` relates it to the tagged form. -/
theorem holMrecDecGen {width : Nat} [NeZero width] {β : Type}
    (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width)
    (body : ProgHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.dec name shape initializer body) state =
      match evalBStateHOLFinite state initializer with
      | none => ret (.inr (some .error, state))
      | some value =>
          if shapeEqHOL shape (shapeOfHOLExact value) then
            tau (holBind
              (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                body (setVarBState name value state))
              (fun a =>
                ret (.inr (match a with
                  | .inl _ => (some .error, state)
                  | .inr (result, state') =>
                      (result, { state' with
                        locals := resVarHOLFinite state'.locals
                          (name, state.locals.lookup name) })))))
          else ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.dec name shape initializer body, state) =
      hProgDec name shape initializer body state from rfl]
  simp only [hProgDec, evalBStateHOLFinite_classical, holIteClassical,
    resVarHOLFinite_classical]
  cases he : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) initializer with
  | none => simp only [holMrec_simps_ret]
  | some value =>
      by_cases hs : shapeEqHOL shape (shapeOfHOLExact value)
      · simp only [hs, ite_true, holMrec_simps_vis_inl]
        rw [holMrec_bind_general]
        simp only [holMrec_simps_ret]
        rw [hProgMrec]
        congr 1
        congr 1
        funext x
        cases x with
        | inl _ => rfl
        | inr answer =>
            rcases answer with ⟨result, state'⟩
            rfl
      · simp only [hs, Bool.false_eq_true, ite_false, holMrec_simps_ret]

/-- Flapjack-specific generalisation of `holMrecSeq` to an arbitrary answer
    type `β`: only the outermost `mrec` sits at the caller's `β`, while both
    nested programs run at the handler's answer type
    (`HolFfiOutcome ⊕ List (BitVec 8)`).  `holMrecSeq` is the special case
    `β = HolFfiOutcome ⊕ List (BitVec 8)`, so that tagged statement is faithful
    rather than over-specialised; `evaluate_mrec_FUNPOW_Ret_io_events` keeps
    HOL's independent `ptree` answer type, which is exactly this outer `β`. -/
theorem holMrecSeqGen {width : Nat} [NeZero width] {β : Type}
    (first second : ProgHOL width) (state : PanBStateFiniteExact width) :
    hProgMrec (β := β) (ProgHOL.seq first second) state =
      tau (holBind
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) first state)
        (fun a =>
          match a with
          | .inl _ => ret (.inr (some .error, state))
          | .inr (result, state') =>
              match result with
              | none =>
                  tau (holBind
                    (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) second state')
                    (fun a' =>
                      ret (.inr (match a' with
                        | .inl _ => (some .error, state)
                        | .inr answer => answer))))
              | some result => ret (.inr (some result, state')))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.seq first second, state) =
      hProgSeq first second state from rfl]
  simp only [hProgSeq, holMrec_simps_vis_inl, holMrec_bind_general]
  congr 1
  congr 1
  funext a
  cases a with
  | inl _ => simp only [holMrec_simps_ret]
  | inr answer =>
      rcases answer with ⟨result, state'⟩
      cases result with
      | none =>
          simp only [holMrec_simps_vis_inl, holMrec_bind_general]
          congr 1
          congr 1
          funext a'
          cases a' with
          | inl _ => simp only [holMrec_simps_ret]
          | inr _ => simp only [holMrec_simps_ret]
      | some result => simp only [holMrec_simps_ret]

/-- `Tau`-iteration arithmetic for the recursive arms: `tau` of an `n`-fold
    iteration is the `(n+1)`-fold iteration, and two iterations compose by
    adding their counts.  Stated generically so the arms can rewrite without
    naming the tree, which would need its full dependent type. -/
private theorem holTauIterateSucc {α ε ρ : Type} (n : Nat) (x : HolItree α ε ρ) :
    tau ((tau^[n]) x) = (tau^[n + 1]) x := by
  rw [Function.iterate_succ_apply']

private theorem holTauIterateAdd {α ε ρ : Type} (n m : Nat) (x : HolItree α ε ρ) :
    (tau^[n]) ((tau^[m]) x) = (tau^[n + m]) x := by
  rw [← Function.iterate_add_apply]

/-- The `Seq` arm of `evaluate_mrec_FUNPOW_Ret_io_events`
    (`pan_itreeEquivProofScript.sml:1698`, `>~[‘Seq’]`).  The first program's
    run is `ihFirst`; when it answers `none` the second runs from the state it
    left, which is `ext (bst s1) s1.clock s1.ffi` by construction, and the two
    stages' event lists agree because each only extends the list and the final
    list is the caller's.  Two `tau` seeds and two nested runs give
    `n = n1 + (n2 + 1) + 1`; when the first answers `some r` the tree stops
    after one seed, `n = n1 + 1`. -/
private theorem mrecFunpowRetP_seq {width : Nat} {σ β : Type} [NeZero width]
    (first second : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (ihFirst : MrecFunpowRetP (width := width) (σ := σ)
      (HolFfiOutcome ⊕ List (BitVec 8)) (first, s))
    (ihSecond : ∀ (res1 : Option (PanSemResultExact width))
      (s1 : PanSemStateFiniteExact width σ),
      evaluateHOLFiniteState s first = (res1, s1) ∧ res1 = none →
      MrecFunpowRetP (width := width) (σ := σ)
        (HolFfiOutcome ⊕ List (BitVec 8)) (second, s1)) :
    MrecFunpowRetP (width := width) (σ := σ) β (.seq first second, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  have hsExt : s = extHOL s' k ffi := hExt
  rw [evaluateHOLFiniteState_seq_line780] at hEval
  dsimp only at hEval
  obtain ⟨res1, s1, hfirstOut⟩ :
      ∃ (res1 : Option (PanSemResultExact width)) (s1 : PanSemStateFiniteExact width σ),
        evaluateHOLFiniteState (extHOL s' k ffi) first = (res1, s1) :=
    ⟨_, _, Prod.mk.eta.symm⟩
  rw [hfirstOut] at hEval
  dsimp only at hEval
  have hfirstOut' : evaluateHOLFiniteState s first = (res1, s1) := by
    rw [hsExt]
    exact hfirstOut
  cases res1 with
  | none =>
      dsimp only at hEval
      have hmono1 : ffi.ioEvents <+: s1.ffi.ioEvents :=
        evaluateHOLFiniteState_ioEvents_mono first (extHOL s' k ffi) none s1 hfirstOut
      have hmono2 : s1.ffi.ioEvents <+: t.ffi.ioEvents :=
        evaluateHOLFiniteState_ioEvents_mono second s1 res t hEval
      have hio1 : s1.ffi.ioEvents = ffi.ioEvents := by
        rw [hIo] at hmono2
        exact (hmono1.eq_of_length
          (Nat.le_antisymm hmono1.length_le hmono2.length_le)).symm
      obtain ⟨n1, hn1⟩ := ihFirst none s1 s' k ffi hfirstOut' hsExt hio1
        (fun fe h => by cases h) (fun h => by cases h)
      have hext1 : s1 = extHOL (bstHOL s1) s1.clock s1.ffi := rfl
      obtain ⟨n2, hn2⟩ := ihSecond none s1 ⟨hfirstOut', rfl⟩ res t (bstHOL s1) s1.clock
        s1.ffi hEval hext1 (by rw [hIo, ← hio1]) hFfi hTimeout
      refine ⟨(n1 + 1) + (n2 + 1), ?_⟩
      rw [holMrecSeqGen first second s']
      rw [hn1]
      rw [holBind_funpow, holBind_ret]
      dsimp only
      rw [hn2]
      rw [holBind_funpow, holBind_ret]
      dsimp only
      rw [holTauIterateSucc]
      rw [holTauIterateSucc]
      rw [holTauIterateAdd]
  | some r =>
      dsimp only at hEval
      have hres : res = some r := (Prod.mk.inj hEval).1.symm
      have ht : t = s1 := (Prod.mk.inj hEval).2.symm
      obtain ⟨n1, hn1⟩ := ihFirst (some r) s1 s' k ffi hfirstOut' hsExt
        (by rw [← hIo, ht]) (fun fe h => hFfi fe (by
          rw [hres]
          exact h))
        (fun h => hTimeout (by
          rw [hres]
          exact h))
      refine ⟨n1 + 1, ?_⟩
      rw [holMrecSeqGen first second s']
      rw [hn1]
      rw [holBind_funpow, holBind_ret]
      dsimp only
      rw [hres, ht]
      rw [holTauIterateSucc]

/-- The `Dec` arm of `evaluate_mrec_FUNPOW_Ret_io_events`
    (`pan_itreeEquivProofScript.sml:1698`, `>~[‘Dec’]`).  The body's run is the
    induction hypothesis at `setVarBState name value s'`; the `tau` seed of
    `holMrecDecGen` then adds exactly one `Tau` step.  The hypothesis is taken
    at the handler's answer type (`HolFfiOutcome ⊕ List (BitVec 8)`), because
    that is where `holMrecDecGen` runs the body, and its premise is the `Dec`
    conjunct of `evaluateIndHOL` verbatim. -/
private theorem mrecFunpowRetP_dec {width : Nat} {σ β : Type} [NeZero width]
    (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width) (body : ProgHOL width)
    (s : PanSemStateFiniteExact width σ)
    (ih : ∀ value : ValueHOL width,
      @evalHOLExact width σ ‹NeZero width› s.toExact
          (fun a => Classical.propDecidable (s.memaddrs a)) initializer = some value ∧
        shape = shapeOfHOLExact value →
      MrecFunpowRetP (width := width) (σ := σ) (HolFfiOutcome ⊕ List (BitVec 8))
        (body, { s with locals := s.locals.update (name, value) })) :
    MrecFunpowRetP (width := width) (σ := σ) β (.dec name shape initializer body, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_dec_total] at hEval
  dsimp only at hEval
  rw [evalExtClassicalMemaddrs s' k ffi initializer] at hEval
  cases hinit : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) initializer with
  | none =>
      simp only [hinit] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecDecGen name shape initializer body s']
      simp only [hinit]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some value =>
      cases hs : shapeEqHOL shape (shapeOfHOLExact value) with
      | false =>
          simp only [hinit, hs, Bool.false_eq_true, ite_false] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecDecGen name shape initializer body s']
          simp only [hinit, hs, Bool.false_eq_true, ite_false]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | true =>
          simp only [hinit, hs, ite_true] at hEval
          rw [setVarExt s' k ffi name value] at hEval
          obtain ⟨resBody, tBody, hbodyOut⟩ :
              ∃ (resBody : Option (PanSemResultExact width))
                (tBody : PanSemStateFiniteExact width σ),
                evaluateHOLFiniteState (extHOL (setVarBState name value s') k ffi) body =
                  (resBody, tBody) := ⟨_, _, Prod.mk.eta.symm⟩
          rw [hbodyOut] at hEval
          dsimp only at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          have hsExt : s = extHOL s' k ffi := hExt
          have hinitEx : @evalHOLExact width σ ‹NeZero width› s.toExact
              (fun a => Classical.propDecidable (s.memaddrs a)) initializer = some value := by
            rw [hsExt]
            rw [evalExtClassicalMemaddrs s' k ffi initializer]
            exact hinit
          have hshape : shape = shapeOfHOLExact value :=
            (shapeEqHOL_eq_true shape (shapeOfHOLExact value)).mp hs
          have hsEq : ({ s with locals := s.locals.update (name, value) } :
              PanSemStateFiniteExact width σ) =
              extHOL (setVarBState name value s') k ffi := by
            rw [hsExt]
            exact setVarExt s' k ffi name value
          have hbodyEval : evaluateHOLFiniteState
              ({ s with locals := s.locals.update (name, value) } :
                PanSemStateFiniteExact width σ) body = (resBody, tBody) := by
            rw [hsEq, hbodyOut]
          have hioEq : tBody.ffi.ioEvents = ffi.ioEvents := by
            rw [← ht] at hIo
            exact hIo
          have hffiEq : ∀ fe : HolFinalEvent, resBody ≠ some (.finalFfi fe) := by
            intro fe hfe
            rw [hres] at hfe
            exact hFfi fe hfe
          have htoEq : resBody ≠ some .timeOut := by
            intro hto
            rw [hres] at hto
            exact hTimeout hto
          obtain ⟨n, hn⟩ := ih value ⟨hinitEx, hshape⟩ resBody tBody
            (setVarBState name value s') k ffi hbodyEval hsEq hioEq hffiEq htoEq
          refine ⟨n + 1, ?_⟩
          rw [holMrecDecGen name shape initializer body s']
          simp only [hinit, hs, ite_true]
          rw [hn]
          rw [holBind_funpow, holBind_ret]
          dsimp only
          rw [hres]
          have hbstEq : ({ bstHOL tBody with
              locals := resVarHOLFinite (bstHOL tBody).locals
                (name, s'.locals.lookup name) } : PanBStateFiniteExact width) = bstHOL t := by
            rw [← ht]
            rfl
          rw [hbstEq]
          rw [Function.iterate_succ_apply']

/-- Flapjack-specific generalisation of `holMrecIf` to an arbitrary answer
    type `β`: only the outermost `mrec` sits at `β`, and the selected branch
    runs at the handler's answer type.  `holMrecIf` is the special case
    `β = HolFfiOutcome ⊕ List (BitVec 8)`. -/
theorem holMrecIfGen {width : Nat} [NeZero width] {β : Type}
    (guard : ExpHOL width) (thenProgram elseProgram : ProgHOL width)
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.ite guard thenProgram elseProgram) state =
      match evalBStateHOLFinite state guard with
      | some (.val (.word value)) =>
          tau (holBind
            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (if value ≠ 0 then thenProgram else elseProgram) state)
            (fun a =>
              ret (.inr (match a with
                | .inl _ => (some .error, state)
                | .inr answer => answer))))
      | _ => ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.ite guard thenProgram elseProgram, state) =
      hProgCond guard thenProgram elseProgram state from rfl]
  simp only [hProgCond, evalBStateHOLFinite_classical, holIteClassical]
  cases he : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) guard with
  | none => simp only [holMrec_simps_ret]
  | some value =>
      cases value with
      | val wordValue =>
          cases wordValue with
          | word _ =>
              simp only [holMrec_simps_vis_inl, holMrec_bind_general]
              congr 1
              congr 1
              funext a
              cases a with
              | inl _ => simp only [holMrec_simps_ret]
              | inr answer =>
                  rcases answer with ⟨result, state'⟩
                  simp only [holMrec_simps_ret]
      | rStruct fields => simp only [holMrec_simps_ret]
      | nStruct name fields => simp only [holMrec_simps_ret]

/-- Flapjack-specific generalisation of `holMrecWhile` to an arbitrary answer
    type `β`: the body runs at the handler's answer type, while the recursive
    occurrences of the loop stay at the caller's `β`.  Unlike `Dec`, `Seq` and
    `If`, the loop is re-entered from a `tau` branch of the `holBind`
    continuation rather than through a nested program, so that branch's answer
    type is the caller's and cannot be re-instantiated at the handler type.
    `holMrecWhile` is the special case `β = HolFfiOutcome ⊕ List (BitVec 8)`,
    which is HOL's statement at `'a = ffi_outcome + word8 list`; the tagged
    rendering is therefore a faithful instance, not a specialisation. -/
theorem holMrecWhileGen {width : Nat} [NeZero width] {β : Type}
    (guard : ExpHOL width) (body : ProgHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.while guard body) state =
      match evalBStateHOLFinite state guard with
      | some (.val (.word value)) =>
          if value = 0 then ret (.inr (none, state))
          else
            tau (holBind (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) body state)
              (fun a =>
                match a with
                | .inl _ => ret (.inr (some .error, state))
                | .inr (result, state') =>
                    match result with
                    | none => tau (hProgMrec (β := β)
                        (ProgHOL.while guard body) state')
                    | some .break => ret (.inr (none, state'))
                    | some .continue => tau (hProgMrec (β := β)
                        (ProgHOL.while guard body) state')
                    | _ => ret (.inr (result, state'))))
      | _ => ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.while guard body, state) =
      hProgWhile guard body state from rfl]
  rw [hProgWhile]
  rw [holIter_thm]
  simp only []
  simp only [evalBStateHOLFinite_classical, holIteClassical]
  cases he : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) guard with
  | none => simp only [holBind_ret, holMrec_simps_ret]
  | some value =>
      cases value with
      | val wordValue =>
          rcases wordValue with ⟨bits⟩
          simp only []
          by_cases hz : bits = 0
          · rw [if_pos hz]
            rw [if_neg (by simp [hz])]
            simp only [holBind_ret, holMrec_simps_ret]
          · rw [if_neg hz]
            rw [if_pos (by exact hz)]
            rw [holBind_vis]
            rw [holMrec_simps_vis_inl]
            rw [holMrec_bind_general]
            congr 1
            congr 1
            funext a
            cases a with
            | inl _ => simp only [holBind_ret, holMrec_simps_ret]
            | inr answer =>
                rcases answer with ⟨result, state'⟩
                simp only []
                cases result with
                | none =>
                    simp only [holBind_ret, holMrec_simps_tau]
                    rfl
                | some res =>
                    cases res with
                    | error => simp only [holBind_ret, holMrec_simps_ret]
                    | timeOut => simp only [holBind_ret, holMrec_simps_ret]
                    | «break» => simp only [holBind_ret, holMrec_simps_ret]
                    | «continue» =>
                        simp only [holBind_ret, holMrec_simps_tau]
                        rfl
                    | returned _ => simp only [holBind_ret, holMrec_simps_ret]
                    | exception _ _ => simp only [holBind_ret, holMrec_simps_ret]
                    | finalFfi _ => simp only [holBind_ret, holMrec_simps_ret]
      | rStruct fields => simp only [holBind_ret, holMrec_simps_ret]
      | nStruct name fields => simp only [holBind_ret, holMrec_simps_ret]

/-- The `If` arm of `evaluate_mrec_FUNPOW_Ret_io_events`
    (`pan_itreeEquivProofScript.sml:1698`, `>~[‘If’]`).  A non-word guard
    answers `Error` without a step; a word guard selects the branch, which is
    the induction hypothesis, and the single `tau` seed of `holMrecIfGen`
    gives `n = n1 + 1`. -/
private theorem mrecFunpowRetP_ite {width : Nat} {σ β : Type} [NeZero width]
    (guard : ExpHOL width) (thenProgram elseProgram : ProgHOL width)
    (s : PanSemStateFiniteExact width σ)
    (ih : ∀ (v1 : ValueHOL width) (v6 : HolWordLab width) (w : BitVec width),
      @evalHOLExact width σ ‹NeZero width› s.toExact
          (fun a => Classical.propDecidable (s.memaddrs a)) guard = some v1 ∧
        v1 = .val v6 ∧ v6 = .word w →
      MrecFunpowRetP (width := width) (σ := σ) (HolFfiOutcome ⊕ List (BitVec 8))
        (if w ≠ 0 then thenProgram else elseProgram, s)) :
    MrecFunpowRetP (width := width) (σ := σ) β
      (.ite guard thenProgram elseProgram, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  have hsExt : s = extHOL s' k ffi := hExt
  rw [evaluateHOLFiniteState_ite] at hEval
  rw [evalExtClassicalMemaddrs s' k ffi guard] at hEval
  cases hguard : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) guard with
  | none =>
      simp only [hguard] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecIfGen guard thenProgram elseProgram s']
      simp only [hguard]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some value =>
      cases value with
      | val wordValue =>
          cases wordValue with
          | word w =>
              simp only [hguard] at hEval
              have hguardEx : @evalHOLExact width σ ‹NeZero width› s.toExact
                  (fun a => Classical.propDecidable (s.memaddrs a)) guard =
                    some (.val (.word w)) := by
                rw [hsExt]
                rw [evalExtClassicalMemaddrs s' k ffi guard]
                exact hguard
              have hEvalS : evaluateHOLFiniteState s
                  (if w ≠ 0 then thenProgram else elseProgram) = (res, t) := by
                by_cases hw : w = 0
                · rw [if_neg (fun h => h hw)]
                  rw [if_pos hw] at hEval
                  rw [← hsExt] at hEval
                  exact hEval
                · rw [if_pos hw]
                  rw [if_neg hw] at hEval
                  rw [← hsExt] at hEval
                  exact hEval
              obtain ⟨n1, hn1⟩ := ih (.val (.word w)) (.word w) w
                ⟨hguardEx, rfl, rfl⟩ res t s' k ffi hEvalS hsExt hIo hFfi hTimeout
              refine ⟨n1 + 1, ?_⟩
              rw [holMrecIfGen guard thenProgram elseProgram s']
              simp only [hguard]
              rw [hn1]
              rw [holBind_funpow, holBind_ret]
              dsimp only
              rw [holTauIterateSucc]
      | rStruct fields =>
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecIfGen guard thenProgram elseProgram s']
          simp only [hguard]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | nStruct name fields =>
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecIfGen guard thenProgram elseProgram s']
          simp only [hguard]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- The `While` arm of `evaluate_mrec_FUNPOW_Ret_io_events`
    (`pan_itreeEquivProofScript.sml:1698`, `>~[‘While’]`).  A non-word guard and
    a zero guard answer `Error`/`none` without a step; the zero-clock timeout
    branch is excluded by `res ≠ SOME TimeOut`.  Otherwise the body runs at the
    decremented clock (the induction hypothesis at the handler answer type) and
    `holMrecWhileGen`'s `tau` seed plus the loop's own induction hypothesis give
    `n = (n1 + 1) + (n2 + 1)` when the body re-enters the loop and `n = n1 + 1`
    when it stops it.  The body's event list is the caller's because the loop's
    run only extends it and the final list is the caller's. -/
private theorem mrecFunpowRetP_while {width : Nat} {σ β : Type} [NeZero width]
    (guard : ExpHOL width) (body : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (ihBody : ∀ (w : BitVec width),
      @evalHOLExact width σ ‹NeZero width› s.toExact
          (fun a => Classical.propDecidable (s.memaddrs a)) guard = some (.val (.word w)) →
      w ≠ 0 → s.clock ≠ 0 →
      MrecFunpowRetP (width := width) (σ := σ) (HolFfiOutcome ⊕ List (BitVec 8))
        (body, PanSemStateFiniteExact.decClockHOLFinite s))
    (ihLoop : ∀ (resBody : Option (PanSemResultExact width))
        (tBody : PanSemStateFiniteExact width σ),
      evaluateHOLFiniteState (PanSemStateFiniteExact.decClockHOLFinite s) body =
          (resBody, tBody) →
      (resBody = none ∨ resBody = some .continue) →
      MrecFunpowRetP (width := width) (σ := σ) β (.while guard body, tBody)) :
    MrecFunpowRetP (width := width) (σ := σ) β (.while guard body, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  have hsExt : s = extHOL s' k ffi := hExt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_while_fixClockRewrite] at hEval
  rw [evalHOLFiniteExtClassical s' k ffi guard] at hEval
  cases hg : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) guard with
  | none =>
      simp only [hg] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [holMrecWhileGen guard body s']
      simp only [hg]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some v =>
      cases v with
      | val wv =>
          cases wv with
          | word value =>
              by_cases hz : value = 0
              · simp only [hg] at hEval
                rw [if_neg (by simp [hz])] at hEval
                have hres := (Prod.mk.inj hEval).1
                have ht := (Prod.mk.inj hEval).2
                subst hres
                rw [← ht]
                refine ⟨0, ?_⟩
                rw [Function.iterate_zero_apply]
                rw [holMrecWhileGen guard body s']
                simp only [hg]
                rw [if_pos hz]
                rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
              · have hne : value ≠ 0 := hz
                simp only [hg] at hEval
                rw [if_pos hne] at hEval
                by_cases hk : k = 0
                · rw [if_pos (by
                    rw [show (extHOL s' k ffi).clock = k from rfl]
                    exact hk)] at hEval
                  exact absurd (Prod.mk.inj hEval).1.symm hTimeout
                · rw [if_neg (by
                    intro h0
                    exact hk ((show (extHOL s' k ffi).clock = k from rfl).symm.trans h0))] at hEval
                  have hdec : PanSemStateFiniteExact.decClockHOLFinite (extHOL s' k ffi) =
                      extHOL s' (k - 1) ffi :=
                    (holExtNormalise s' k ffi s'.locals s'.memory k ffi k ffi).2.2.2.2
                  rw [hdec] at hEval
                  obtain ⟨resBody, tBody, hbodyOut⟩ :
                      ∃ (resBody : Option (PanSemResultExact width))
                        (tBody : PanSemStateFiniteExact width σ),
                        evaluateHOLFiniteState (extHOL s' (k - 1) ffi) body =
                          (resBody, tBody) :=
                    ⟨_, _, Prod.mk.eta.symm⟩
                  rw [hbodyOut] at hEval
                  dsimp only at hEval
                  have hguardEx : @evalHOLExact width σ ‹NeZero width› s.toExact
                      (fun a => Classical.propDecidable (s.memaddrs a)) guard =
                        some (.val (.word value)) := by
                    rw [hsExt]
                    rw [evalExtClassicalMemaddrs s' k ffi guard]
                    exact hg
                  have hclockN : s.clock ≠ 0 := by
                    rw [hsExt]
                    exact hk
                  have hbodyEval : evaluateHOLFiniteState
                      (PanSemStateFiniteExact.decClockHOLFinite s) body =
                        (resBody, tBody) := by
                    rw [hsExt, hdec]
                    exact hbodyOut
                  have hsBodyExt : PanSemStateFiniteExact.decClockHOLFinite s =
                      extHOL s' (k - 1) ffi := by
                    rw [hsExt]
                    exact hdec
                  cases resBody with
                  | none =>
                      simp only [] at hEval
                      have hmono1 : ffi.ioEvents <+: tBody.ffi.ioEvents :=
                        evaluateHOLFiniteState_ioEvents_mono body (extHOL s' (k - 1) ffi)
                          none tBody hbodyOut
                      have hmono2 : tBody.ffi.ioEvents <+: t.ffi.ioEvents :=
                        evaluateHOLFiniteState_ioEvents_mono (.while guard body) tBody res t hEval
                      have hioBody : tBody.ffi.ioEvents = ffi.ioEvents := by
                        rw [hIo] at hmono2
                        exact (hmono1.eq_of_length
                          (Nat.le_antisymm hmono1.length_le hmono2.length_le)).symm
                      obtain ⟨n1, hn1⟩ := ihBody value hguardEx hne hclockN none tBody
                        s' (k - 1) ffi hbodyEval hsBodyExt hioBody
                        (fun fe h => by cases h) (fun h => by cases h)
                      obtain ⟨n2, hn2⟩ := ihLoop none tBody hbodyEval (Or.inl rfl) res t
                        (bstHOL tBody) tBody.clock tBody.ffi hEval rfl
                        (by rw [hIo, hioBody]) hFfi hTimeout
                      refine ⟨(n1 + 1) + (n2 + 1), ?_⟩
                      rw [holMrecWhileGen guard body s']
                      simp only [hg]
                      rw [if_neg hne]
                      rw [hn1]
                      rw [holBind_funpow, holBind_ret]
                      dsimp only
                      rw [hn2]
                      rw [holTauIterateSucc]
                      rw [holTauIterateSucc]
                      rw [holTauIterateAdd]
                  | some resBody' =>
                      cases resBody' with
                      | «continue» =>
                          simp only [] at hEval
                          have hmono1 : ffi.ioEvents <+: tBody.ffi.ioEvents :=
                            evaluateHOLFiniteState_ioEvents_mono body (extHOL s' (k - 1) ffi)
                              (some .continue) tBody hbodyOut
                          have hmono2 : tBody.ffi.ioEvents <+: t.ffi.ioEvents :=
                            evaluateHOLFiniteState_ioEvents_mono (.while guard body) tBody res t
                              hEval
                          have hioBody : tBody.ffi.ioEvents = ffi.ioEvents := by
                            rw [hIo] at hmono2
                            exact (hmono1.eq_of_length
                              (Nat.le_antisymm hmono1.length_le hmono2.length_le)).symm
                          obtain ⟨n1, hn1⟩ := ihBody value hguardEx hne hclockN (some .continue)
                            tBody s' (k - 1) ffi hbodyEval hsBodyExt hioBody
                            (fun fe h => by cases h) (fun h => by cases h)
                          obtain ⟨n2, hn2⟩ := ihLoop (some .continue) tBody hbodyEval
                            (Or.inr rfl) res t (bstHOL tBody) tBody.clock tBody.ffi hEval rfl
                            (by rw [hIo, hioBody]) hFfi hTimeout
                          refine ⟨(n1 + 1) + (n2 + 1), ?_⟩
                          rw [holMrecWhileGen guard body s']
                          simp only [hg]
                          rw [if_neg hne]
                          rw [hn1]
                          rw [holBind_funpow, holBind_ret]
                          dsimp only
                          rw [hn2]
                          rw [holTauIterateSucc]
                          rw [holTauIterateSucc]
                          rw [holTauIterateAdd]
                      | «break» =>
                          simp only [] at hEval
                          have hres := (Prod.mk.inj hEval).1
                          have ht := (Prod.mk.inj hEval).2
                          subst hres
                          rw [← ht]
                          obtain ⟨n1, hn1⟩ := ihBody value hguardEx hne hclockN (some .break)
                            tBody s' (k - 1) ffi hbodyEval hsBodyExt
                            (by
                              rw [← ht] at hIo
                              exact hIo)
                            (fun fe h => by cases h) (fun h => by cases h)
                          refine ⟨n1 + 1, ?_⟩
                          rw [holMrecWhileGen guard body s']
                          simp only [hg]
                          rw [if_neg hne]
                          rw [hn1]
                          rw [holBind_funpow, holBind_ret]
                          dsimp only
                          rw [holTauIterateSucc]
                      | error =>
                          simp only [] at hEval
                          have hres := (Prod.mk.inj hEval).1
                          have ht := (Prod.mk.inj hEval).2
                          subst hres
                          rw [← ht]
                          obtain ⟨n1, hn1⟩ := ihBody value hguardEx hne hclockN (some .error)
                            tBody s' (k - 1) ffi hbodyEval hsBodyExt
                            (by
                              rw [← ht] at hIo
                              exact hIo) hFfi hTimeout
                          refine ⟨n1 + 1, ?_⟩
                          rw [holMrecWhileGen guard body s']
                          simp only [hg]
                          rw [if_neg hne]
                          rw [hn1]
                          rw [holBind_funpow, holBind_ret]
                          dsimp only
                          rw [holTauIterateSucc]
                      | timeOut =>
                          simp only [] at hEval
                          have hres := (Prod.mk.inj hEval).1
                          exact absurd hres.symm hTimeout
                      | returned retv =>
                          simp only [] at hEval
                          have hres := (Prod.mk.inj hEval).1
                          have ht := (Prod.mk.inj hEval).2
                          subst hres
                          rw [← ht]
                          obtain ⟨n1, hn1⟩ := ihBody value hguardEx hne hclockN
                            (some (.returned retv)) tBody s' (k - 1) ffi hbodyEval hsBodyExt
                            (by
                              rw [← ht] at hIo
                              exact hIo) hFfi hTimeout
                          refine ⟨n1 + 1, ?_⟩
                          rw [holMrecWhileGen guard body s']
                          simp only [hg]
                          rw [if_neg hne]
                          rw [hn1]
                          rw [holBind_funpow, holBind_ret]
                          dsimp only
                          rw [holTauIterateSucc]
                      | exception eid exn =>
                          simp only [] at hEval
                          have hres := (Prod.mk.inj hEval).1
                          have ht := (Prod.mk.inj hEval).2
                          subst hres
                          rw [← ht]
                          obtain ⟨n1, hn1⟩ := ihBody value hguardEx hne hclockN
                            (some (.exception eid exn)) tBody s' (k - 1) ffi hbodyEval hsBodyExt
                            (by
                              rw [← ht] at hIo
                              exact hIo) hFfi hTimeout
                          refine ⟨n1 + 1, ?_⟩
                          rw [holMrecWhileGen guard body s']
                          simp only [hg]
                          rw [if_neg hne]
                          rw [hn1]
                          rw [holBind_funpow, holBind_ret]
                          dsimp only
                          rw [holTauIterateSucc]
                      | finalFfi fe =>
                          simp only [] at hEval
                          have hres := (Prod.mk.inj hEval).1
                          exact absurd hres.symm (hFfi fe)
      | rStruct fields =>
          simp only [hg] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecWhileGen guard body s']
          simp only [hg]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | nStruct name fields =>
          simp only [hg] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [holMrecWhileGen guard body s']
          simp only [hg]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- Flapjack-specific proof-irrelevance bridge for the finite/broad carrier
    roundtrip; HOL has no declaration for this plumbing.  Stated locally
    because the `shMemStore` arm has to identify `t` with a broad state whose
    finite-support proof is supplied by the store, and rewriting under
    `ofExact` would otherwise trip the dependent-motive check. -/
private theorem ofExact_of_toExact_eq {width : Nat} {σ : Type} [NeZero width]
    (broad : PanSemStateExact width σ) (finite : PanSemStateFiniteExact width σ)
    (h : broad = finite.toExact) (support : broad.FiniteSupport) :
    PanSemStateFiniteExact.ofExact broad support = finite := by
  cases h
  exact PanSemStateFiniteExact.ofExact_toExact finite

/-- The `shMemStore` arm: an `FFI_return` from the shared-memory write changes
    the FFI event list, contradicting the unchanged-event hypothesis;
    `FFI_final` contradicts the no-`FinalFFI` hypothesis; the `Error` branches
    return the original state and take `n = 0`. -/
private theorem mrecFunpowRetP_shMemStore {width : Nat} {σ β : Type} [NeZero width]
    (operation : OpSize) (address value : ExpHOL width)
    (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β
      (.shMemStore operation address value, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [evaluateHOLFiniteState_shMemStore_total] at hEval
  dsimp only at hEval
  rw [evalExtClassicalMemaddrs s' k ffi address] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) address with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [hProgMrec]
      rw [show hProg (β := β) (ProgHOL.shMemStore operation address value, s') =
          hProgShMemStore (eventWidth := 8) operation address value s' from rfl]
      rw [hProgShMemStore]
      simp only [holIteClassical]
      simp only [hd]
      simp only [holMrec_simps_ret]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
  | some d =>
      cases d with
      | val v =>
          cases v with
          | word addr =>
              rw [evalExtClassicalMemaddrs s' k ffi value] at hEval
              cases hs : @evalBStateHOLFinite width ‹NeZero width› s'
                  (fun a => Classical.propDecidable (s'.memaddrs a)) value with
              | none =>
                  simp only [hd, hs] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  refine ⟨0, ?_⟩
                  rw [Function.iterate_zero_apply]
                  rw [hProgMrec]
                  rw [show hProg (β := β) (ProgHOL.shMemStore operation address value, s') =
                      hProgShMemStore (eventWidth := 8) operation address value s'
                      from rfl]
                  rw [hProgShMemStore]
                  simp only [holIteClassical]
                  simp only [hd, hs]
                  simp only [holMrec_simps_ret]
                  rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
              | some sv =>
                  cases sv with
                  | val wv =>
                      cases wv with
                      | word bytes =>
                          simp only [hd, hs] at hEval
                          cases hout : shMemStoreHOLExact (extHOL s' k ffi).toExact bytes addr
                              (nbOpHOL operation) with
                          | mk resOut tOut =>
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              by_cases hnb : nbOpHOL operation = 0
                              · by_cases hm : s'.shMemaddrs addr
                                · have hmE :
                                    (extHOL s' k ffi).toExact.shMemaddrs addr := hm
                                  cases hc : callFFIHOL (extHOL s' k ffi).toExact.ffi
                                      (.sharedMem HolShmemOp.mappedWrite)
                                      [BitVec.ofNat 8 (nbOpHOL operation)]
                                      (panWordToBytesHOL bytes false ++
                                        panWordToBytesHOL addr false) with
                                  | ret newFfi newBytes =>
                                      have hout' :
                                          shMemStoreHOLExact (extHOL s' k ffi).toExact
                                            bytes addr (nbOpHOL operation) =
                                          (none, { (extHOL s' k ffi).toExact with
                                            ffi := newFfi }) := by
                                        unfold shMemStoreHOLExact
                                        rw [if_pos hnb, if_pos hmE]
                                        simp only [hc]
                                      have htffi : t.ffi.ioEvents =
                                          (shMemStoreHOLExact (extHOL s' k ffi).toExact
                                            bytes addr (nbOpHOL operation)).2.ffi.ioEvents := by
                                        rw [← ht]
                                        rfl
                                      have hXffi :
                                          (shMemStoreHOLExact (extHOL s' k ffi).toExact
                                            bytes addr (nbOpHOL operation)).2.ffi = newFfi := by
                                        have hX := congrArg Prod.snd hout'
                                        rw [hX]
                                      rw [htffi, hXffi] at hIo
                                      exact absurd hIo (callFFIHOL_ret_ioEvents_ne _ newFfi
                                        _ _ _ newBytes hc (by
                                          intro h
                                          cases h))
                                  | final event =>
                                      have hout' :
                                          shMemStoreHOLExact (extHOL s' k ffi).toExact
                                            bytes addr (nbOpHOL operation) =
                                          (some (.finalFfi event),
                                            (extHOL s' k ffi).toExact) := by
                                        unfold shMemStoreHOLExact
                                        rw [if_pos hnb, if_pos hmE]
                                        simp only [hc]
                                      have hresFinal : res = some (.finalFfi event) :=
                                        hres.symm.trans (congrArg Prod.fst hout')
                                      exact absurd hresFinal (hFfi event)
                                · have hmE :
                                    ¬((extHOL s' k ffi).toExact.shMemaddrs addr) := hm
                                  have hout' :
                                      shMemStoreHOLExact (extHOL s' k ffi).toExact
                                        bytes addr (nbOpHOL operation) =
                                      (some .error, (extHOL s' k ffi).toExact) := by
                                    unfold shMemStoreHOLExact
                                    rw [if_pos hnb, if_neg hmE]
                                  have hX :
                                      (shMemStoreHOLExact (extHOL s' k ffi).toExact
                                        bytes addr (nbOpHOL operation)).2 =
                                        (extHOL s' k ffi).toExact :=
                                    congrArg Prod.snd hout'
                                  have ht' : t = extHOL s' k ffi := by
                                    rw [← ht]
                                    exact ofExact_of_toExact_eq _ _ hX _
                                  rw [ht']
                                  refine ⟨0, ?_⟩
                                  rw [Function.iterate_zero_apply]
                                  rw [hProgMrec]
                                  rw [show hProg (β := β)
                                      (ProgHOL.shMemStore operation address value, s') =
                                      hProgShMemStore (eventWidth := 8) operation address value s'
                                      from rfl]
                                  rw [hProgShMemStore]
                                  simp only [holIteClassical]
                                  simp only [hd, hs]
                                  rw [if_pos hnb, if_neg hm]
                                  simp only [holMrec_simps_ret]
                                  rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                                  rw [hres.symm.trans (congrArg Prod.fst hout')]
                              · by_cases hm : s'.shMemaddrs (panByteAlignHOL addr)
                                · have hmE :
                                    (extHOL s' k ffi).toExact.shMemaddrs
                                      (panByteAlignHOL addr) := hm
                                  cases hc : callFFIHOL (extHOL s' k ffi).toExact.ffi
                                      (.sharedMem HolShmemOp.mappedWrite)
                                      [BitVec.ofNat 8 (nbOpHOL operation)]
                                      ((panWordToBytesHOL bytes false).take
                                          (nbOpHOL operation) ++
                                        panWordToBytesHOL addr false) with
                                  | ret newFfi newBytes =>
                                      have hout' :
                                          shMemStoreHOLExact (extHOL s' k ffi).toExact
                                            bytes addr (nbOpHOL operation) =
                                          (none, { (extHOL s' k ffi).toExact with
                                            ffi := newFfi }) := by
                                        unfold shMemStoreHOLExact
                                        rw [if_neg hnb, if_pos hmE]
                                        simp only [hc]
                                      have htffi : t.ffi.ioEvents =
                                          (shMemStoreHOLExact (extHOL s' k ffi).toExact
                                            bytes addr (nbOpHOL operation)).2.ffi.ioEvents := by
                                        rw [← ht]
                                        rfl
                                      have hXffi :
                                          (shMemStoreHOLExact (extHOL s' k ffi).toExact
                                            bytes addr (nbOpHOL operation)).2.ffi = newFfi := by
                                        have hX := congrArg Prod.snd hout'
                                        rw [hX]
                                      rw [htffi, hXffi] at hIo
                                      exact absurd hIo (callFFIHOL_ret_ioEvents_ne _ newFfi
                                        _ _ _ newBytes hc (by
                                          intro h
                                          cases h))
                                  | final event =>
                                      have hout' :
                                          shMemStoreHOLExact (extHOL s' k ffi).toExact
                                            bytes addr (nbOpHOL operation) =
                                          (some (.finalFfi event),
                                            (extHOL s' k ffi).toExact) := by
                                        unfold shMemStoreHOLExact
                                        rw [if_neg hnb, if_pos hmE]
                                        simp only [hc]
                                      have hresFinal : res = some (.finalFfi event) :=
                                        hres.symm.trans (congrArg Prod.fst hout')
                                      exact absurd hresFinal (hFfi event)
                                · have hmE :
                                    ¬((extHOL s' k ffi).toExact.shMemaddrs
                                      (panByteAlignHOL addr)) := hm
                                  have hout' :
                                      shMemStoreHOLExact (extHOL s' k ffi).toExact
                                        bytes addr (nbOpHOL operation) =
                                      (some .error, (extHOL s' k ffi).toExact) := by
                                    unfold shMemStoreHOLExact
                                    rw [if_neg hnb, if_neg hmE]
                                  have hX :
                                      (shMemStoreHOLExact (extHOL s' k ffi).toExact
                                        bytes addr (nbOpHOL operation)).2 =
                                        (extHOL s' k ffi).toExact :=
                                    congrArg Prod.snd hout'
                                  have ht' : t = extHOL s' k ffi := by
                                    rw [← ht]
                                    exact ofExact_of_toExact_eq _ _ hX _
                                  rw [ht']
                                  refine ⟨0, ?_⟩
                                  rw [Function.iterate_zero_apply]
                                  rw [hProgMrec]
                                  rw [show hProg (β := β)
                                      (ProgHOL.shMemStore operation address value, s') =
                                      hProgShMemStore (eventWidth := 8) operation address value s'
                                      from rfl]
                                  rw [hProgShMemStore]
                                  simp only [holIteClassical]
                                  simp only [hd, hs]
                                  rw [if_neg hnb, if_neg hm]
                                  simp only [holMrec_simps_ret]
                                  rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                                  rw [hres.symm.trans (congrArg Prod.fst hout')]
                  | rStruct fields =>
                      simp only [hd, hs] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [hProgMrec]
                      rw [show hProg (β := β)
                          (ProgHOL.shMemStore operation address value, s') =
                          hProgShMemStore (eventWidth := 8) operation address value s'
                          from rfl]
                      rw [hProgShMemStore]
                      simp only [holIteClassical]
                      simp only [hd, hs]
                      simp only [holMrec_simps_ret]
                      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                  | nStruct name fields =>
                      simp only [hd, hs] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [hProgMrec]
                      rw [show hProg (β := β)
                          (ProgHOL.shMemStore operation address value, s') =
                          hProgShMemStore (eventWidth := 8) operation address value s'
                          from rfl]
                      rw [hProgShMemStore]
                      simp only [holIteClassical]
                      simp only [hd, hs]
                      simp only [holMrec_simps_ret]
                      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [hProgMrec]
          rw [show hProg (β := β) (ProgHOL.shMemStore operation address value, s') =
              hProgShMemStore (eventWidth := 8) operation address value s' from rfl]
          rw [hProgShMemStore]
          simp only [holIteClassical]
          simp only [hd]
          simp only [holMrec_simps_ret]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      | nStruct name fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [hProgMrec]
          rw [show hProg (β := β) (ProgHOL.shMemStore operation address value, s') =
              hProgShMemStore (eventWidth := 8) operation address value s' from rfl]
          rw [hProgShMemStore]
          simp only [holIteClassical]
          simp only [hd]
          simp only [holMrec_simps_ret]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]

/-- The `shMemLoad` arm: an `FFI_return` from the shared-memory read changes the
    FFI event list, contradicting the unchanged-event hypothesis; `FFI_final`
    contradicts the no-`FinalFFI` hypothesis; every failed match returns the
    original state and takes `n = 0`. -/
private theorem mrecFunpowRetP_shMemLoad {width : Nat} {σ β : Type} [NeZero width]
    (operation : OpSize) (kind : VarKind) (name : MlS)
    (address : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β
      (.shMemLoad operation kind name address, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  rw [hExt] at hEval
  rw [evaluateHOLFiniteState_shMemLoad_source] at hEval
  dsimp only at hEval
  rw [evalHOLFinite_eq_toExact] at hEval
  rw [evalExtClassicalMemaddrs s' k ffi address] at hEval
  rw [show PanSemStateFiniteExact.lookupKvarHOLFinite kind name (extHOL s' k ffi) =
      lookupKvarBState kind name s' from rfl] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› s'
      (fun a => Classical.propDecidable (s'.memaddrs a)) address with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      rw [← ht]
      refine ⟨0, ?_⟩
      rw [Function.iterate_zero_apply]
      rw [hProgMrec]
      rw [show hProg (β := β) (ProgHOL.shMemLoad operation kind name address, s') =
          hProgShMemLoad (eventWidth := 8) operation kind name address s' from rfl]
      rw [hProgShMemLoad]
      simp only [holIteClassical]
      simp only [hd]
      simp only [holMrec_simps_ret]
      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
      rw [← hres]
  | some d =>
      cases d with
      | val v =>
          cases v with
          | word addr =>
              cases hk : lookupKvarBState kind name s' with
              | none =>
                  simp only [hd, hk] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  rw [← ht]
                  refine ⟨0, ?_⟩
                  rw [Function.iterate_zero_apply]
                  rw [hProgMrec]
                  rw [show hProg (β := β) (ProgHOL.shMemLoad operation kind name address, s') =
                      hProgShMemLoad (eventWidth := 8) operation kind name address s'
                      from rfl]
                  rw [hProgShMemLoad]
                  simp only [holIteClassical]
                  simp only [hd, hk]
                  simp only [holMrec_simps_ret]
                  rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                  rw [← hres]
              | some kv =>
                  cases kv with
                  | val wv =>
                      cases wv with
                      | word w =>
                          simp only [hd, hk] at hEval
                          by_cases hnb : nbOpHOL operation = 0
                          · by_cases hm : (extHOL s' k ffi).shMemaddrs addr
                            · cases hc : callFFIHOL (extHOL s' k ffi).ffi
                                  (.sharedMem HolShmemOp.mappedRead)
                                  [BitVec.ofNat 8 (nbOpHOL operation)]
                                  (panWordToBytesHOL addr false) with
                              | ret newFfi newBytes =>
                                  unfold shMemLoadHOLFiniteExact at hEval
                                  rw [if_pos hnb, if_pos hm] at hEval
                                  simp only [hc] at hEval
                                  have ht := (Prod.mk.inj hEval).2
                                  have htffi : t.ffi.ioEvents = newFfi.ioEvents := by
                                    rw [← ht]
                                    rfl
                                  rw [htffi] at hIo
                                  exact absurd hIo (callFFIHOL_ret_ioEvents_ne _ newFfi
                                    _ _ _ newBytes hc (by
                                      intro h
                                      cases h))
                              | final event =>
                                  unfold shMemLoadHOLFiniteExact at hEval
                                  rw [if_pos hnb, if_pos hm] at hEval
                                  simp only [hc] at hEval
                                  have hres := (Prod.mk.inj hEval).1
                                  exact absurd hres.symm (hFfi event)
                            · unfold shMemLoadHOLFiniteExact at hEval
                              rw [if_pos hnb, if_neg hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              rw [← ht]
                              refine ⟨0, ?_⟩
                              rw [Function.iterate_zero_apply]
                              rw [hProgMrec]
                              rw [show hProg (β := β)
                                  (ProgHOL.shMemLoad operation kind name address, s') =
                                  hProgShMemLoad (eventWidth := 8) operation kind name address
                                    s' from rfl]
                              rw [hProgShMemLoad]
                              simp only [holIteClassical]
                              simp only [hd, hk]
                              rw [show s'.shMemaddrs addr =
                                (extHOL s' k ffi).shMemaddrs addr from rfl]
                              rw [if_pos hnb, if_neg hm]
                              simp only [holMrec_simps_ret]
                              rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                              rw [← hres]
                          · by_cases hm : (extHOL s' k ffi).shMemaddrs (panByteAlignHOL addr)
                            · cases hc : callFFIHOL (extHOL s' k ffi).ffi
                                  (.sharedMem HolShmemOp.mappedRead)
                                  [BitVec.ofNat 8 (nbOpHOL operation)]
                                  (panWordToBytesHOL addr false) with
                              | ret newFfi newBytes =>
                                  unfold shMemLoadHOLFiniteExact at hEval
                                  rw [if_neg hnb, if_pos hm] at hEval
                                  simp only [hc] at hEval
                                  have ht := (Prod.mk.inj hEval).2
                                  have htffi : t.ffi.ioEvents = newFfi.ioEvents := by
                                    rw [← ht]
                                    rfl
                                  rw [htffi] at hIo
                                  exact absurd hIo (callFFIHOL_ret_ioEvents_ne _ newFfi
                                    _ _ _ newBytes hc (by
                                      intro h
                                      cases h))
                              | final event =>
                                  unfold shMemLoadHOLFiniteExact at hEval
                                  rw [if_neg hnb, if_pos hm] at hEval
                                  simp only [hc] at hEval
                                  have hres := (Prod.mk.inj hEval).1
                                  exact absurd hres.symm (hFfi event)
                            · unfold shMemLoadHOLFiniteExact at hEval
                              rw [if_neg hnb, if_neg hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              rw [← ht]
                              refine ⟨0, ?_⟩
                              rw [Function.iterate_zero_apply]
                              rw [hProgMrec]
                              rw [show hProg (β := β)
                                  (ProgHOL.shMemLoad operation kind name address, s') =
                                  hProgShMemLoad (eventWidth := 8) operation kind name address
                                    s' from rfl]
                              rw [hProgShMemLoad]
                              simp only [holIteClassical]
                              simp only [hd, hk]
                              rw [show s'.shMemaddrs (panByteAlignHOL addr) =
                                (extHOL s' k ffi).shMemaddrs (panByteAlignHOL addr) from rfl]
                              rw [if_neg hnb, if_neg hm]
                              simp only [holMrec_simps_ret]
                              rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                              rw [← hres]
                  | rStruct fields =>
                      simp only [hd, hk] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      rw [← ht]
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [hProgMrec]
                      rw [show hProg (β := β)
                          (ProgHOL.shMemLoad operation kind name address, s') =
                          hProgShMemLoad (eventWidth := 8) operation kind name address s'
                          from rfl]
                      rw [hProgShMemLoad]
                      simp only [holIteClassical]
                      simp only [hd, hk]
                      simp only [holMrec_simps_ret]
                      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                      rw [← hres]
                  | nStruct name' fields =>
                      simp only [hd, hk] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      rw [← ht]
                      refine ⟨0, ?_⟩
                      rw [Function.iterate_zero_apply]
                      rw [hProgMrec]
                      rw [show hProg (β := β)
                          (ProgHOL.shMemLoad operation kind name address, s') =
                          hProgShMemLoad (eventWidth := 8) operation kind name address s'
                          from rfl]
                      rw [hProgShMemLoad]
                      simp only [holIteClassical]
                      simp only [hd, hk]
                      simp only [holMrec_simps_ret]
                      rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
                      rw [← hres]
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [hProgMrec]
          rw [show hProg (β := β) (ProgHOL.shMemLoad operation kind name address, s') =
              hProgShMemLoad (eventWidth := 8) operation kind name address s' from rfl]
          rw [hProgShMemLoad]
          simp only [holIteClassical]
          simp only [hd]
          simp only [holMrec_simps_ret]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
          rw [← hres]
      | nStruct name' fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          rw [← ht]
          refine ⟨0, ?_⟩
          rw [Function.iterate_zero_apply]
          rw [hProgMrec]
          rw [show hProg (β := β) (ProgHOL.shMemLoad operation kind name address, s') =
              hProgShMemLoad (eventWidth := 8) operation kind name address s' from rfl]
          rw [hProgShMemLoad]
          simp only [holIteClassical]
          simp only [hd]
          simp only [holMrec_simps_ret]
          rw [(holBstExtId s' k ffi s'.locals s'.memory k ffi).1]
          rw [← hres]

/-- Flapjack-specific unfolding identity for the `extCall` arm: the
    caller-answer-type `mrec` run of an `extCall` is `holMrec` seeded with the
    handler tree, which the arm then reduces per branch.  HOL has no
    declaration for this β-generalisation. -/
private theorem hProgMrec_extCall_eq {width : Nat} [NeZero width] {β : Type}
    (function : MlS) (configuration configurationLength array arrayLength : ExpHOL width)
    (state : PanBStateFiniteExact width) :
    hProgMrec (β := β) (ProgHOL.extCall function configuration configurationLength
        array arrayLength) state =
      holMrec (fun step : ProgHOL width × PanBStateFiniteExact width =>
          hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) step)
        (hProgExtCall (resultWidth := width)
          (β := Option (PanSemResultExact width) × PanBStateFiniteExact width)
          (γ := ProgHOL width × PanBStateFiniteExact width) (δ := β)
          function configuration configurationLength array arrayLength state) := rfl

/-- Flapjack-specific projection bridge for the `extCall` return state: the
    handler rebuilds `{ state with memory := m }` after the FFI call, and the
    evaluator rebuilds the same finite state through `ofExact`; `bstHOL` reads
    only the finite fields, so both agree.  HOL has no declaration for this
    representation plumbing. -/
private theorem bstHOL_ofExact_memory_ffi {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (memory : RiscV.Word width → HolWordLab width) (ffi : HolFfiState σ)
    (support :
      ({ state.toExact with memory := memory, ffi := ffi } :
        PanSemStateExact width σ).FiniteSupport) :
    bstHOL (PanSemStateFiniteExact.ofExact { state.toExact with memory := memory, ffi := ffi }
        support) = { bstHOL state with memory := memory } := by
  rw [ofExact_update_memory_ffi]
  rfl

/-- Flapjack-specific projection bridge: rebuilding the broad return state of an
    external call through `ofExact` keeps the new FFI state. -/
private theorem ffi_ofExact_memory_ffi {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (memory : RiscV.Word width → HolWordLab width) (ffi : HolFfiState σ)
    (support :
      ({ state.toExact with memory := memory, ffi := ffi } :
        PanSemStateExact width σ).FiniteSupport) :
    (PanSemStateFiniteExact.ofExact { state.toExact with memory := memory, ffi := ffi }
        support).ffi = ffi := by
  rw [ofExact_update_memory_ffi]

/-- Flapjack-specific β-generalisation of the tagged `mrec_ExtCall`: the same
    handler tree at the caller's answer type, so that the `extCall` arm of
    `evaluate_mrec_FUNPOW_Ret_io_events` can run at an arbitrary `β`.  HOL has
    no declaration for this generalisation; the proof is the one of
    `mrec_ExtCall`, whose scrutinees do not mention `β`. -/
private theorem holMrecExtCallGen {width : Nat} [NeZero width] {β : Type}
    (functionName : MlS) (configurationPtr configurationLength
      arrayPointer arrayLength : ExpHOL width)
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := β)
        (ProgHOL.extCall functionName configurationPtr configurationLength
          arrayPointer arrayLength) state =
      match (evalBStateHOLFinite state configurationPtr,
          evalBStateHOLFinite state configurationLength,
          evalBStateHOLFinite state arrayPointer,
          evalBStateHOLFinite state arrayLength) with
      | (some (.val (.word configurationAddress)), some (.val (.word configurationSize)),
          some (.val (.word arrayAddress)), some (.val (.word arraySize))) =>
          match (readBytearrayWordHOL (byteWidth := 8) configurationAddress
                configurationSize.toNat
                (@panMemLoadByteWord8HOL width _ state.memory state.memaddrs
                  (fun a => Classical.propDecidable (state.memaddrs a)) state.be),
              readBytearrayWordHOL (byteWidth := 8) arrayAddress arraySize.toNat
                (@panMemLoadByteWord8HOL width _ state.memory state.memaddrs
                  (fun a => Classical.propDecidable (state.memaddrs a)) state.be)) with
          | (some configurationBytes, some arrayBytes) =>
              if functionName.explode ≠ [] then
                vis (HolFfiName.extCall functionName, configurationBytes, arrayBytes)
                  (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                    | .inl (.inl outcome) =>
                        (some (.finalFfi (HolFinalEvent.mk
                          (HolFfiName.extCall functionName) configurationBytes
                          arrayBytes outcome)), emptyLocalsBState state)
                    | .inl (.inr newBytes) =>
                        if newBytes.length = arrayBytes.length then
                          (none, { state with memory :=
                            (@panWriteBytearrayWord8HOL width _ arrayAddress newBytes
                              state.memory state.memaddrs
                              (fun a => Classical.propDecidable (state.memaddrs a))
                              state.be) })
                        else
                          (some (.finalFfi (HolFinalEvent.mk
                            (HolFfiName.extCall functionName) configurationBytes
                            arrayBytes HolFfiOutcome.failed)),
                            emptyLocalsBState state)
                    | .inr _ => (some .error, state))))))
              else
                ret (.inr (none, { state with memory :=
                  (@panWriteBytearrayWord8HOL width _ arrayAddress arrayBytes
                    state.memory state.memaddrs
                    (fun a => Classical.propDecidable (state.memaddrs a))
                    state.be) }))
          | (_, _) => ret (.inr (some .error, state))
      | (_, _, _, _) => ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := β)
      (ProgHOL.extCall functionName configurationPtr configurationLength
        arrayPointer arrayLength, state) =
      hProgExtCall (resultWidth := width)
        (β := Option (PanSemResultExact width) × PanBStateFiniteExact width)
        (γ := ProgHOL width × PanBStateFiniteExact width) (δ := β)
        functionName configurationPtr configurationLength
        arrayPointer arrayLength state from rfl]
  rw [hProgExtCall]
  simp only [evalBStateHOLFinite_classical, holIteClassical]
  cases h1 : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) configurationPtr with
  | none => simp only [holMrec_simps_ret]
  | some v1 =>
      cases v1 with
      | val w1 =>
          cases w1 with
          | word configurationAddress =>
              cases h2 : @evalBStateHOLFinite width _ state
                  (fun a => Classical.propDecidable (state.memaddrs a))
                  configurationLength with
              | none => simp only [holMrec_simps_ret]
              | some v2 =>
                  cases v2 with
                  | val w2 =>
                      cases w2 with
                      | word configurationSize =>
                          cases h3 : @evalBStateHOLFinite width _ state
                              (fun a => Classical.propDecidable (state.memaddrs a))
                              arrayPointer with
                          | none => simp only [holMrec_simps_ret]
                          | some v3 =>
                              cases v3 with
                              | val w3 =>
                                  cases w3 with
                                  | word arrayAddress =>
                                      cases h4 : @evalBStateHOLFinite width _ state
                                          (fun a => Classical.propDecidable
                                            (state.memaddrs a)) arrayLength with
                                      | none => simp only [holMrec_simps_ret]
                                      | some v4 =>
                                          cases v4 with
                                          | val w4 =>
                                              cases w4 with
                                              | word arraySize =>
                                                  simp only [readBytearrayWordHOL]
                                                  cases hread1 : readBytearrayGenericHOL
                                                      configurationAddress
                                                      configurationSize.toNat
                                                      (@panMemLoadByteWord8HOL width _
                                                        state.memory state.memaddrs
                                                        (fun a => Classical.propDecidable
                                                          (state.memaddrs a)) state.be) with
                                                  | none => simp only [holMrec_simps_ret]
                                                  | some configurationBytes =>
                                                      cases hread2 : readBytearrayGenericHOL
                                                          arrayAddress
                                                          arraySize.toNat
                                                          (@panMemLoadByteWord8HOL width _
                                                            state.memory state.memaddrs
                                                            (fun a => Classical.propDecidable
                                                              (state.memaddrs a)) state.be) with
                                                      | none => simp only [holMrec_simps_ret]
                                                      | some arrayBytes =>
                                                          by_cases hn :
                                                              functionName.explode ≠ []
                                                          · simp only [if_pos hn,
                                                              holMrec_simps_vis_inr]
                                                            unfold hProgStep
                                                            congr 1
                                                            funext x
                                                            cases x with
                                                            | inl y =>
                                                                cases y with
                                                                | inl o => rfl
                                                                | inr nb =>
                                                                    rfl
                                                            | inr v => rfl
                                                          · simp only [if_neg hn,
                                                              holMrec_simps_ret]
                                          | rStruct _ => simp only [holMrec_simps_ret]
                                          | nStruct _ _ => simp only [holMrec_simps_ret]
                              | rStruct _ => simp only [holMrec_simps_ret]
                              | nStruct _ _ => simp only [holMrec_simps_ret]
                  | rStruct _ => simp only [holMrec_simps_ret]
                  | nStruct _ _ => simp only [holMrec_simps_ret]
      | rStruct _ => simp only [holMrec_simps_ret]
      | nStruct _ _ => simp only [holMrec_simps_ret]

/-- Flapjack-specific plain-instance restatement of the tagged `ExtCall`
    evaluator equation: the four expression checks are stated with
    `evalBStateHOLFinite` at the ambient `DecidablePred` instance, so that the
    arm's `cases` hypotheses match them syntactically (the tagged equation
    carries the explicit classical instance, which `cases` cannot match and
    `simp` will not rewrite under a hypothesis's match scrutinee).  HOL has no
    declaration for this rendering. -/
private theorem evaluateHOLFiniteState_extCall_plain {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) [DecidablePred s.memaddrs] (k : Nat) (ffi : HolFfiState σ)
    (function : MlS)
    (configuration configurationLength array arrayLength : ExpHOL width) :
    evaluateHOLFiniteState (extHOL s k ffi)
        (.extCall function configuration configurationLength array arrayLength : ProgHOL width) =
      match evalBStateHOLFinite s configuration,
          evalBStateHOLFinite s configurationLength,
          evalBStateHOLFinite s array,
          evalBStateHOLFinite s arrayLength with
      | some (.val (.word address1)), some (.val (.word length1)),
        some (.val (.word address2)), some (.val (.word length2)) =>
          match readBytearrayWordHOL (byteWidth := 8) address1 length1.toNat
                (@panMemLoadByteWord8HOL width _ s.memory s.memaddrs
                  (fun a => Classical.propDecidable (s.memaddrs a)) s.be),
              readBytearrayWordHOL (byteWidth := 8) address2 length2.toNat
                (@panMemLoadByteWord8HOL width _ s.memory s.memaddrs
                  (fun a => Classical.propDecidable (s.memaddrs a)) s.be) with
          | some bytes1, some bytes2 =>
              match callFFIHOL ffi (.extCall function) bytes1 bytes2 with
              | .final event =>
                  (some (.finalFfi event), emptyLocalsHOLFinite (extHOL s k ffi))
              | .ret newFfi newBytes =>
                  (none, PanSemStateFiniteExact.ofExact
                    { (extHOL s k ffi).toExact with
                      memory := @panWriteBytearrayWord8HOL width _ address2 newBytes
                        s.memory s.memaddrs
                        (fun a => Classical.propDecidable (s.memaddrs a)) s.be
                      ffi := newFfi }
                    (by
                      change ({ (extHOL s k ffi).toExact with
                        memory := @panWriteBytearrayWord8HOL width _ address2 newBytes
                          s.memory s.memaddrs
                          (fun a => Classical.propDecidable (s.memaddrs a)) s.be
                        ffi := newFfi } : PanSemStateExact width σ).FiniteSupport
                      simpa [PanSemStateExact.FiniteSupport] using
                        (extHOL s k ffi).toExact_finiteSupport))
          | _, _ => (some .error, extHOL s k ffi)
      | _, _, _, _ => (some .error, extHOL s k ffi) := by
  rw [evaluateHOLFiniteState_extCall_source]
  simp only [evalHOLFinite_eq_toExact]
  rw [evalExtClassicalMemaddrs s k ffi configuration]
  rw [evalExtClassicalMemaddrs s k ffi configurationLength]
  rw [evalExtClassicalMemaddrs s k ffi array]
  rw [evalExtClassicalMemaddrs s k ffi arrayLength]
  rw [show (extHOL s k ffi).memory = s.memory from rfl]
  rw [show (extHOL s k ffi).memaddrs = s.memaddrs from rfl]
  rw [show (extHOL s k ffi).be = s.be from rfl]
  rw [show (extHOL s k ffi).ffi = ffi from rfl]
  simp only [← evalBStateHOLFinite_classical]
  rfl

/-- Flapjack-specific bookkeeping for the `extCall` arm's `Error` branches: the
    evaluator answered `Error` with the unchanged state, which is already the
    handler's `Ret`, so the run has length `n = 0`.  HOL proves these branches
    inline. -/
private theorem mrecFunpowRetP_extCall_error {width : Nat} {σ β : Type} [NeZero width]
    (function : MlS) (configuration configurationLength array arrayLength : ExpHOL width)
    (s : PanBStateFiniteExact width) (t : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width)) (k : Nat) (ffi : HolFfiState σ)
    (hTree : hProgMrec (β := β)
        (ProgHOL.extCall function configuration configurationLength array arrayLength) s =
      ret (.inr (some .error, s)))
    (hres : some .error = res) (ht : extHOL s k ffi = t) :
    ∃ n, hProgMrec (β := β)
        (ProgHOL.extCall function configuration configurationLength array arrayLength) s =
      (tau^[n]) (ret (.inr (res, bstHOL t))) := by
  refine ⟨0, ?_⟩
  rw [Function.iterate_zero_apply, ← hres, ← ht, hTree]
  rfl

/-- The `ExtCall` arm of `evaluate_mrec_FUNPOW_Ret_io_events`
    (`pan_itreeEquivProofScript.sml:1698`, `>~[‘ExtCall’]`).  Four expression
    checks and both byte-array reads must succeed; a final FFI event refutes
    `hFfi`, and a returning call is possible only on the identity external-call
    name (`callFFIHOL_return_unchanged`), which is the handler's empty-name
    shortcut: `n = 0` with the array bytes written straight into memory. -/
private theorem mrecFunpowRetP_extCall {width : Nat} {σ β : Type} [NeZero width]
    (function : MlS) (configuration configurationLength array arrayLength : ExpHOL width)
    (s : PanSemStateFiniteExact width σ) :
    MrecFunpowRetP (width := width) (σ := σ) β
      (.extCall function configuration configurationLength array arrayLength, s) := by
  classical
  unfold MrecFunpowRetP
  intro res t s' k ffi hEval hExt hIo hFfi hTimeout
  change ∃ n, hProgMrec (β := β)
      (ProgHOL.extCall function configuration configurationLength array arrayLength) s' =
    (tau^[n]) (ret (.inr (res, bstHOL t)))
  rw [hExt] at hEval
  rw [evaluateHOLFiniteState_extCall_plain s' k ffi function configuration
    configurationLength array arrayLength] at hEval
  have hTree : hProgMrec (β := β)
      (ProgHOL.extCall function configuration configurationLength array arrayLength) s' = _ :=
    holMrecExtCallGen function configuration configurationLength array arrayLength s'
  cases h1 : evalBStateHOLFinite s' configuration with
  | none =>
      simp only [h1] at hEval
      exact mrecFunpowRetP_extCall_error function configuration configurationLength array
        arrayLength s' t res k ffi (by
          rw [hTree]
          simp only [h1]) (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
  | some v1 =>
      cases v1 with
      | val w1 =>
          cases w1 with
          | word configurationAddress =>
              cases h2 : evalBStateHOLFinite s' configurationLength with
              | none =>
                  simp only [h1, h2] at hEval
                  exact mrecFunpowRetP_extCall_error function configuration configurationLength
                    array arrayLength s' t res k ffi (by
                      rw [hTree]
                      simp only [h1, h2]) (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
              | some v2 =>
                  cases v2 with
                  | val w2 =>
                      cases w2 with
                      | word configurationSize =>
                          cases h3 : evalBStateHOLFinite s' array with
                          | none =>
                              simp only [h1, h2, h3] at hEval
                              exact mrecFunpowRetP_extCall_error function configuration
                                configurationLength array arrayLength s' t res k ffi (by
                                  rw [hTree]
                                  simp only [h1, h2, h3])
                                (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
                          | some v3 =>
                              cases v3 with
                              | val w3 =>
                                  cases w3 with
                                  | word arrayAddress =>
                                      cases h4 : evalBStateHOLFinite s' arrayLength with
                                      | none =>
                                          simp only [h1, h2, h3, h4] at hEval
                                          exact mrecFunpowRetP_extCall_error function
                                            configuration configurationLength array arrayLength
                                            s' t res k ffi (by
                                              rw [hTree]
                                              simp only [h1, h2, h3, h4])
                                            (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
                                      | some v4 =>
                                          cases v4 with
                                          | val w4 =>
                                              cases w4 with
                                              | word arraySize =>
                                                  cases hread1 : readBytearrayGenericHOL
                                                      configurationAddress
                                                      configurationSize.toNat
                                                      (@panMemLoadByteWord8HOL width _
                                                        s'.memory s'.memaddrs
                                                        (fun a => Classical.propDecidable
                                                          (s'.memaddrs a)) s'.be) with
                                                  | none =>
                                                      simp only [readBytearrayWordHOL, h1, h2,
                                                        h3, h4, hread1] at hEval
                                                      exact mrecFunpowRetP_extCall_error
                                                        function configuration
                                                        configurationLength array arrayLength
                                                        s' t res k ffi (by
                                                          rw [hTree]
                                                          simp only [readBytearrayWordHOL,
                                                            h1, h2, h3, h4, hread1])
                                                        (Prod.mk.inj hEval).1
                                                        (Prod.mk.inj hEval).2
                                                  | some configurationBytes =>
                                                      cases hread2 : readBytearrayGenericHOL
                                                          arrayAddress arraySize.toNat
                                                          (@panMemLoadByteWord8HOL width _
                                                            s'.memory s'.memaddrs
                                                            (fun a => Classical.propDecidable
                                                              (s'.memaddrs a)) s'.be) with
                                                      | none =>
                                                          simp only [readBytearrayWordHOL, h1, h2,
                                                            h3, h4, hread1, hread2] at hEval
                                                          exact mrecFunpowRetP_extCall_error
                                                            function configuration
                                                            configurationLength array
                                                            arrayLength s' t res k ffi (by
                                                              rw [hTree]
                                                              simp only [readBytearrayWordHOL,
                                                                h1, h2, h3, h4, hread1, hread2])
                                                            (Prod.mk.inj hEval).1
                                                            (Prod.mk.inj hEval).2
                                                      | some arrayBytes =>
                                                          simp only [readBytearrayWordHOL, h1, h2,
                                                            h3, h4, hread1, hread2] at hEval
                                                          cases hc : callFFIHOL ffi
                                                              (.extCall function)
                                                              configurationBytes arrayBytes with
                                                          | final event =>
                                                              rw [hc] at hEval
                                                              exact absurd
                                                                (Prod.mk.inj hEval).1.symm
                                                                (hFfi event)
                                                          | ret newFfi newBytes =>
                                                              rw [hc] at hEval
                                                              have htffi : t.ffi = newFfi := by
                                                                rw [← (Prod.mk.inj hEval).2]
                                                                exact ffi_ofExact_memory_ffi
                                                                  (extHOL s' k ffi) _ newFfi _
                                                              have hffi :
                                                                newFfi.ioEvents = ffi.ioEvents := by
                                                                rw [← htffi]
                                                                exact hIo
                                                              have hnext : newFfi = ffi :=
                                                                callFFIHOL_ret_ffi_eq_of_ioEvents_eq
                                                                  ffi newFfi (.extCall function)
                                                                  configurationBytes arrayBytes
                                                                  newBytes hc hffi
                                                              rw [hnext] at hc
                                                              have hempty :=
                                                                (callFFIHOL_return_unchanged
                                                                  ffi (.extCall function)
                                                                  configurationBytes arrayBytes
                                                                  newBytes).mp hc
                                                              have hfn : function =
                                                                Basis.Pure.MlString.MlString.implode
                                                                  [] :=
                                                                (HolFfiName.extCall.injEq _ _).mp
                                                                  hempty.1
                                                              have hexplode :
                                                                function.explode = [] := by
                                                                rw [hfn]
                                                                rfl
                                                              have hbst :
                                                                bstHOL t = { s' with memory :=
                                                                (@panWriteBytearrayWord8HOL width _
                                                                    arrayAddress newBytes
                                                                    s'.memory s'.memaddrs
                                                                (fun a => Classical.propDecidable
                                                                  (s'.memaddrs a)) s'.be) } := by
                                                                rw [← (Prod.mk.inj hEval).2]
                                                                exact bstHOL_ofExact_memory_ffi
                                                                  (extHOL s' k ffi) _ newFfi _
                                                              refine ⟨0, ?_⟩
                                                              rw [Function.iterate_zero_apply]
                                                              rw [← (Prod.mk.inj hEval).1, hbst]
                                                              rw [hTree]
                                                              simp only [readBytearrayWordHOL,
                                                                h1, h2, h3, h4, hread1, hread2]
                                                              rw [if_neg (by simp [hexplode])]
                                                              rw [hempty.2]
                                          | rStruct _ =>
                                              simp only [h1, h2, h3, h4] at hEval
                                              exact mrecFunpowRetP_extCall_error function
                                                configuration configurationLength array arrayLength
                                                s' t res k ffi (by
                                                  rw [hTree]
                                                  simp only [h1, h2, h3, h4])
                                                (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
                                          | nStruct _ _ =>
                                              simp only [h1, h2, h3, h4] at hEval
                                              exact mrecFunpowRetP_extCall_error function
                                                configuration configurationLength array arrayLength
                                                s' t res k ffi (by
                                                  rw [hTree]
                                                  simp only [h1, h2, h3, h4])
                                                (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
                              | rStruct _ =>
                                  simp only [h1, h2, h3] at hEval
                                  exact mrecFunpowRetP_extCall_error function configuration
                                    configurationLength array arrayLength s' t res k ffi (by
                                      rw [hTree]
                                      simp only [h1, h2, h3])
                                    (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
                              | nStruct _ _ =>
                                  simp only [h1, h2, h3] at hEval
                                  exact mrecFunpowRetP_extCall_error function configuration
                                    configurationLength array arrayLength s' t res k ffi (by
                                      rw [hTree]
                                      simp only [h1, h2, h3])
                                    (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
                  | rStruct _ =>
                      simp only [h1, h2] at hEval
                      exact mrecFunpowRetP_extCall_error function configuration
                        configurationLength array arrayLength s' t res k ffi (by
                          rw [hTree]
                          simp only [h1, h2]) (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
                  | nStruct _ _ =>
                      simp only [h1, h2] at hEval
                      exact mrecFunpowRetP_extCall_error function configuration
                        configurationLength array arrayLength s' t res k ffi (by
                          rw [hTree]
                          simp only [h1, h2]) (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
      | rStruct _ =>
          simp only [h1] at hEval
          exact mrecFunpowRetP_extCall_error function configuration configurationLength array
            arrayLength s' t res k ffi (by
              rw [hTree]
              simp only [h1]) (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2
      | nStruct _ _ =>
          simp only [h1] at hEval
          exact mrecFunpowRetP_extCall_error function configuration configurationLength array
            arrayLength s' t res k ffi (by
              rw [hTree]
              simp only [h1]) (Prod.mk.inj hEval).1 (Prod.mk.inj hEval).2

/-- Flapjack-specific β-generalisation of the tagged `mrec_Call`: the same
    handler tree at the caller's answer type, so that the `call` arm of
    `evaluate_mrec_FUNPOW_Ret_io_events` can run at an arbitrary `β`.  HOL has
    no declaration for this generalisation; the proof is the one of
    `mrec_Call`, whose scrutinees do not mention `β`. -/
private theorem holMrecCallGen {width : Nat} [NeZero width] {β : Type}
    (callType : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
    (functionName : MlS) (arguments : List (ExpHOL width))
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.call callType functionName arguments) state =
      match arguments.mapM (evalBStateHOLFinite state) with
      | none => ret (.inr (some .error, state))
      | some args =>
          match lookupCodeCanonicalHOL state.code functionName args with
          | none => ret (.inr (some .error, state))
          | some (calleeProgram, newLocals, resultShape) =>
              tau (holBind
                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) calleeProgram
                  { state with locals := newLocals })
                (fun a => holMrec hProgStep
                  (hHandleCallRet callType resultShape state a))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.call callType functionName arguments, state) =
      hProgCall (β := HolFfiOutcome ⊕ List (BitVec 8))
        (γ := HolFfiName × List (BitVec 8) × List (BitVec 8)) (δ := β)
        callType functionName arguments state from rfl]
  rw [hProgCall]
  simp only [holMapMEvalClassical, lookupCodeCanonicalHOL_classical]
  cases hm : List.mapM (fun e => @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) e) arguments with
  | none => simp only [holMrec_simps_ret]
  | some args =>
      simp
      split
      · rename_i hsome
        simp only [hsome, holMrec_simps_vis_inl]
        rw [holMrec_bind_general]
        rw [hProgMrec]
      · rename_i hnone
        simp only [hnone, holMrec_simps_ret]

/-- Flapjack-specific β-generalisation of the tagged `mrec_DecCall`: the same
    handler tree at the caller's answer type.  HOL has no declaration for this
    generalisation. -/
private theorem holMrecDecCallGen {width : Nat} [NeZero width] {β : Type}
    (resultVariable : MlS) (shape : ShapeHOL) (functionName : MlS)
    (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := β)
        (ProgHOL.decCall resultVariable shape functionName arguments continuation) state =
      match arguments.mapM (evalBStateHOLFinite state) with
      | none => ret (.inr (some .error, state))
      | some args =>
          match lookupCodeCanonicalHOL state.code functionName args with
          | none => ret (.inr (some .error, state))
          | some (calleeProgram, newLocals, resultShape) =>
              tau (holBind
                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) calleeProgram
                  { state with locals := newLocals })
                (fun a => holMrec hProgStep
                  (hHandleDecCallRet resultVariable shape continuation resultShape
                    state a))) := by
  rw [hProgMrec]
  rw [show hProg (β := β)
      (ProgHOL.decCall resultVariable shape functionName arguments continuation, state) =
      hProgDecCall (β := HolFfiOutcome ⊕ List (BitVec 8))
        (γ := HolFfiName × List (BitVec 8) × List (BitVec 8)) (δ := β)
        resultVariable shape functionName arguments continuation state from rfl]
  rw [hProgDecCall]
  simp only [holMapMEvalClassical, lookupCodeCanonicalHOL_classical]
  cases hm : List.mapM (fun e => @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) e) arguments with
  | none => simp only [holMrec_simps_ret]
  | some args =>
      simp
      split
      · rename_i hsome
        simp only [hsome, holMrec_simps_vis_inl]
        rw [holMrec_bind_general]
        rw [hProgMrec]
      · rename_i hnone
        simp only [hnone, holMrec_simps_ret]

/-- Flapjack-specific bridge for the call/decCall arms: the evaluator's
    argument-list check at `extHOL s k ffi` is the tree's `mapM` at the B state
    `s`.  HOL has no declaration for this rendering. -/
private theorem evalListExtBState {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (arguments : List (ExpHOL width)) :
    @evalListHOLFinite width σ ‹NeZero width› (extHOL s k ffi)
        (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a)) arguments =
      arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e) :=
  evalListExtClassical s k ffi arguments

/-- The evaluator's callee entry `{ s.decClockHOLFinite with locals := newlocals }`
    is the tree's `ext` of `s'` at the decremented clock with the callee locals:
    the identity the call and decCall arms need to align their induction-hypothesis
    premises with the tree's callee entry. -/
private theorem decCallEntry_eq_extHOL {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (s' : PanBStateFiniteExact width)
    (k : Nat) (ffi : HolFfiState σ)
    (newlocals : HolFiniteMapExact MlS (ValueHOL width))
    (hsExt : s = extHOL s' k ffi) :
    { s.decClockHOLFinite with locals := newlocals } =
      extHOL { s' with locals := newlocals } (k - 1) ffi := by
  subst hsExt
  rfl

/-- `bstHOL` commutes with replacing the locals, so the evaluator's continuation
    state and the tree's handler state agree after the `bstate` projection. -/
private theorem bstHOL_setLocals {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (locals : HolFiniteMapExact MlS (ValueHOL width)) :
    bstHOL { state with locals := locals } = { bstHOL state with locals := locals } := rfl

/-- `bstHOL` commutes with clearing the locals, so the evaluator's
    `empty_locals` answer and the tree's `emptyLocalsBState` agree after the
    `bstate` projection. -/
private theorem bstHOL_emptyLocals {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ) :
    bstHOL (emptyLocalsHOLFinite state) = emptyLocalsBState (bstHOL state) := rfl

end Flapjack
