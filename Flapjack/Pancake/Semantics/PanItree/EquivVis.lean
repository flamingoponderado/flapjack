module

public import Flapjack.Pancake.Semantics.PanItree.NondivInr
public import Flapjack.Pancake.Semantics.PanItree.EquivNondiv
public import Flapjack.Pancake.Semantics.PanProps.EvalInvariant
public import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockEq
public import Flapjack.Pancake.Semantics.PanProps.EvaluateMinClock

@[expose] public section

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

/-- Exact finite-evaluator version of HOL `io_events_eq_imp_ffi_eq`: equal
    endpoint event logs force equality of the complete FFI state. -/
theorem evalFfiEqOfIoEvents {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width))
    (t : PanSemStateFiniteExact width σ)
    (hEval : PanSemStateFiniteExact.evaluateHOLFiniteState s p = (res, t))
    (hIo : s.ffi.ioEvents = t.ffi.ioEvents) :
    t.ffi = s.ffi := by
  let sp := PanPropsEvalStateFiniteExact.ofPanSemFinite s
  let tp := PanPropsEvalStateFiniteExact.ofPanSemFinite t
  have hsp : PanPropsEvalStateFiniteExact.toPanSemFinite sp = s :=
    PanPropsEvalStateFiniteExact.toPanSemFinite_ofPanSemFinite (state := s)
  have htp : PanPropsEvalStateFiniteExact.toPanSemFinite tp = t :=
    PanPropsEvalStateFiniteExact.toPanSemFinite_ofPanSemFinite (state := t)
  have hpair : evaluatePanPropsHOLFiniteState sp p = (res, tp) := by
    unfold evaluatePanPropsHOLFiniteState
    dsimp only
    rw [hsp, hEval]
  have hIo' : sp.ffi.ioEvents = tp.ffi.ioEvents := by
    simpa [sp, tp, PanPropsEvalStateFiniteExact.ofPanSemFinite,
      PanSemStateFiniteExact.toExact, PanPropsEvalStateFiniteExact.toExact] using hIo
  have hffi := ioEventsEqImpFfiEqHOLFinite p sp res tp hpair hIo'
  simpa [sp, tp, PanPropsEvalStateFiniteExact.ofPanSemFinite,
    PanSemStateFiniteExact.toExact, PanPropsEvalStateFiniteExact.toExact] using hffi

/-- If an evaluation starts at `state.ffi.ioEvents = target.ioEvents` and its
    endpoint log is a prefix of `target.ioEvents`, then the endpoint FFI state
    equals the starting FFI state. -/
theorem evalFfiEqOfPrefix {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (state : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width))
    (t : PanSemStateFiniteExact width σ)
    (target : HolFfiState σ)
    (hEval : PanSemStateFiniteExact.evaluateHOLFiniteState state p = (res, t))
    (hInit : state.ffi.ioEvents = target.ioEvents)
    (hPref : t.ffi.ioEvents <+: target.ioEvents) :
    t.ffi = state.ffi := by
  have hmono : state.ffi.ioEvents <+: t.ffi.ioEvents :=
    evaluateHOLFiniteState_ioEvents_mono p state res t hEval
  have hEqIo : state.ffi.ioEvents = t.ffi.ioEvents := by
    apply hmono.eq_of_length
    have hlen1 := hmono.length_le
    have hlen2 := hPref.length_le
    have hInitLen : state.ffi.ioEvents.length = target.ioEvents.length := by
      rw [hInit]
    omega
  exact evalFfiEqOfIoEvents p state res t hEval hEqIo

/-- The exact `evaluate_add_clock_eq` lifted at a finite state: evaluating a
    non-timeout run with an added clock preserves the result and shifts the
    final clock only. -/
theorem evalAddClockEq {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (t : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width))
    (st : PanSemStateFiniteExact width σ) (ck : Nat)
    (h : PanSemStateFiniteExact.evaluateHOLFiniteState t p = (res, st) ∧
      res ≠ some .timeOut) :
    PanSemStateFiniteExact.evaluateHOLFiniteState
        { t with clock := t.clock + ck } p =
      (res, { st with clock := st.clock + ck }) :=
  panPropsEvaluateAddClockEq p t res st ck h

/-- The exact `evaluate_min_clock` at a finite state. -/
theorem evalMinClock {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (state : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width))
    (post : PanSemStateFiniteExact width σ) :
    PanSemStateFiniteExact.evaluateHOLFiniteState state p = (res, post) ∧
        res ≠ some .timeOut →
      ∃ clock, PanSemStateFiniteExact.evaluateHOLFiniteState
          { state with clock := clock } p =
        (res, { post with clock := 0 }) := by
  intro ⟨hEval, hnt⟩
  let sp := PanPropsEvalStateFiniteExact.ofPanSemFinite state
  let ppost := PanPropsEvalStateFiniteExact.ofPanSemFinite post
  have hsp : PanPropsEvalStateFiniteExact.toPanSemFinite sp = state :=
    PanPropsEvalStateFiniteExact.toPanSemFinite_ofPanSemFinite (state := state)
  have hppost : PanPropsEvalStateFiniteExact.toPanSemFinite ppost = post :=
    PanPropsEvalStateFiniteExact.toPanSemFinite_ofPanSemFinite (state := post)
  have hpair : PanPropsEvalStateFiniteExact.evaluateHOLFinitePair sp p =
      (res, ppost) := by
    unfold PanPropsEvalStateFiniteExact.evaluateHOLFinitePair
    dsimp only
    rw [hsp, hEval]
  obtain ⟨clock, hclock⟩ :=
    evaluateMinClockHOLFinite p sp res ppost ⟨hpair, hnt⟩
  refine ⟨clock, ?_⟩
  have hpairEq : PanPropsEvalStateFiniteExact.evaluateHOLFinitePair
      { sp with clock := clock } p = (res, { ppost with clock := 0 }) := hclock
  unfold PanPropsEvalStateFiniteExact.evaluateHOLFinitePair at hpairEq
  dsimp only at hpairEq
  rw [show ({ sp with clock := clock } : PanPropsEvalStateFiniteExact width σ).toPanSemFinite =
      { state with clock := clock } from rfl] at hpairEq
  have hres : (PanSemStateFiniteExact.evaluateHOLFiniteState
      { state with clock := clock } p).1 = res :=
    (Prod.mk.inj hpairEq).1
  have hst0 : PanPropsEvalStateFiniteExact.ofPanSemFinite
      (PanSemStateFiniteExact.evaluateHOLFiniteState
        { state with clock := clock } p).2 = { ppost with clock := 0 } :=
    (Prod.mk.inj hpairEq).2
  have hst := congrArg PanPropsEvalStateFiniteExact.toPanSemFinite hst0
  simp only [PanPropsEvalStateFiniteExact.toPanSemFinite_ofPanSemFinite,
    ppost] at hst
  exact Prod.ext hres hst

end Flapjack
