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

end Flapjack
