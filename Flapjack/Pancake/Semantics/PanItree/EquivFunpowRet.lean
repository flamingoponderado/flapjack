module

public import Flapjack.Pancake.Semantics.PanItree.EquivMrec
public import Flapjack.Pancake.Semantics.PanSem.EvaluateInd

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
evaluator (the same instance-irrelevance argument as in `EquivMrec`), and the
`is_valid_value`/`set_kvar` operations commute with `ext`.  These are private
copies because the originals in `EquivMrec` are file-private. -/

/-- Instance irrelevance of the exact evaluator. -/
private theorem retEvalHOLExactInst {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateExact width σ) (h1 h2 : DecidablePred state.memaddrs)
    (e : ExpHOL width) :
    @evalHOLExact width σ ‹NeZero width› state h1 e =
      @evalHOLExact width σ ‹NeZero width› state h2 e :=
  congrArg (fun i => @evalHOLExact width σ ‹NeZero width› state i e)
    (Subsingleton.elim h1 h2)

/-- The evaluator's exact `eval` on an `ext`-built state is the handler's
    `bstate` evaluator. -/
private theorem retEvalExtClassical {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (e : ExpHOL width) :
    @evalHOLExact width σ ‹NeZero width› (extHOL s k ffi).toExact
        (fun a => Classical.propDecidable ((extHOL s k ffi).toExact.memaddrs a)) e =
      @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e := by
  rw [retEvalHOLExactInst (h1 := fun a => Classical.propDecidable (
      (extHOL s k ffi).toExact.memaddrs a))
    (h2 := fun a => Classical.propDecidable (s.memaddrs a))]
  exact holEvalExt (s := s) (t := k) (ffi := ffi) (e := e)
    (h := fun a => Classical.propDecidable (s.memaddrs a))

/-- The finite evaluator on an `ext`-built state is the handler's `bstate`
    evaluator, at the `.memaddrs` instance the `evaluate` clauses use. -/
private theorem retEvalHOLFiniteExtClassical {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (e : ExpHOL width) :
    @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width› (extHOL s k ffi)
        (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a)) e =
      @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e :=
  retEvalExtClassical s k ffi e

/-- `is_valid_value` commutes with `ext`. -/
private theorem retIsValidValueExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (kind : VarKind) (name : MlS) {vw : Nat} [NeZero vw] (v : ValueHOL vw) :
    PanSemStateFiniteExact.isValidValueHOLFinite (extHOL s k ffi) kind name v =
      isValidValueBState s kind name v := rfl

private theorem retSetVarExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (name : MlS) (v : ValueHOL width) :
    PanSemStateFiniteExact.setVarHOLFinite name v (extHOL s k ffi) =
      extHOL (setVarBState name v s) k ffi := rfl

private theorem retSetGlobalExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (name : MlS) (v : ValueHOL width) :
    PanSemStateFiniteExact.setGlobalHOLFinite name v (extHOL s k ffi) =
      extHOL (setGlobalBState name v s) k ffi := rfl

private theorem retSetKvarExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (kind : VarKind) (name : MlS) (v : ValueHOL width) :
    PanSemStateFiniteExact.setKvarHOLFinite kind name v (extHOL s k ffi) =
      extHOL (setKvarBState kind name v s) k ffi := by
  cases kind
  · exact retSetVarExt s k ffi name v
  · exact retSetGlobalExt s k ffi name v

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
  rw [retEvalHOLFiniteExtClassical s' k ffi expression] at hEval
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
      rw [retIsValidValueExt s' k ffi kind name value] at hEval
      cases hvalid : isValidValueBState s' kind name value with
      | true =>
          simp only [hvalid, ite_true] at hEval
          rw [retSetKvarExt s' k ffi kind name value] at hEval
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
  rw [retEvalHOLFiniteExtClassical s' k ffi expression] at hEval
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

end Flapjack
