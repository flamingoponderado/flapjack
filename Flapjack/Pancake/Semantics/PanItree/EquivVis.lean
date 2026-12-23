module

public import Flapjack.Pancake.Semantics.PanItree.NondivInr
public import Flapjack.Pancake.Semantics.PanItree.EquivNondiv
public import Flapjack.Pancake.Semantics.PanProps.EvalInvariant
public import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockEq
public import Flapjack.Pancake.Semantics.PanProps.EvaluateMinClock
public import Flapjack.Pancake.Semantics.PanItree.EquivForward
public import Flapjack.Pancake.Semantics.PanItree.EquivMrec
public import Flapjack.Pancake.Semantics.PanProps.EvaluateClockSubCall

@[expose] public section

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.Basis.Pure.MlString
open PanSemStateFiniteExact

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

def ConstFfi {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ) : Prop :=
  ∀ k, s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
    { s with clock := k + s.clock } p).2.ffi

theorem constFfi_dec_body {width : Nat} {σ : Type} [NeZero width]
    (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width) (body : ProgHOL width)
    (s : PanSemStateFiniteExact width σ) (value : ValueHOL width)
    (hInit : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) initializer = some value)
    (hShape : shapeEqHOL (shapeOfHOLExact value) shape = true)
    (hffi : ConstFfi (.dec name shape initializer body) s) :
    ConstFfi body (setVarHOLFinite name value s) := by
  intro k
  have hffiK := hffi k
  let state : PanSemStateFiniteExact width σ := { s with clock := k + s.clock }
  have hInitEval : @evalHOLExact width σ ‹NeZero width›
      state.toExact (fun a => Classical.propDecidable (state.memaddrs a)) initializer =
      some value := by
    rw [evalExact_bstate_classical]
    exact hInit
  have hShapeEval : shapeEqHOL shape (shapeOfHOLExact value) = true := by
    have heq := (shapeEqHOL_eq_true _ _).mp hShape
    exact (shapeEqHOL_eq_true _ _).mpr heq.symm
  have hEvalDec := evaluateHOLFiniteState_dec_total state name shape initializer body
  simp only [hInitEval, hShapeEval, ite_true] at hEvalDec
  change s.ffi = (evaluateHOLFiniteState state
    (.dec name shape initializer body)).2.ffi at hffiK
  rw [hEvalDec] at hffiK
  have hBody := hffiK
  -- unfold the body output endpoint ffi from the dec endpoint
  change s.ffi = (evaluateHOLFiniteState
    (setVarHOLFinite name value state) body).2.ffi at hBody
  simpa [state, setVarHOLFinite, ConstFfi] using hBody

theorem retNeTauIterVis {width : Nat} [NeZero width]
    {r : PanItreePayload width} {n : Nat} {a : HolEv}
    {g : PanItreePayload width → HolPtree width} :
    (ret r : HolPtree width) ≠ (tau^[n]) (vis a g) := by
  cases n with
  | zero => exact holRetNeVis r a g
  | succ m =>
      rw [Function.iterate_succ_apply']
      exact holRetNeTau r _

private theorem extHOL_bst_withClock {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (k : Nat) :
    extHOL (bstHOL s) k s.ffi = { s with clock := k } := by
  cases s
  rfl

theorem constFfi_seq_second_of_ret {width : Nat} {σ : Type} [NeZero width]
    (first second : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (m : Nat) (rstate : PanBStateFiniteExact width)
    (hClock : s.clock = 0)
    (hffi : ConstFfi (.seq first second) s)
    (hRet : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) first (bstHOL s) =
      (tau^[m]) (ret (.inr (none, rstate)))) :
    ConstFfi second (extHOL rstate 0 s.ffi) := by
  classical
  obtain ⟨k, k', hAll, _, _, _⟩ :=
    holMrecFunpowRetEvaluate first (bstHOL s) m none rstate hRet
  have hAt := hAll s.ffi
  rw [extHOL_bst_withClock] at hAt
  obtain ⟨c, hc⟩ := evalMinClock first { s with clock := k } none
    (extHOL rstate k' s.ffi) ⟨hAt, by simp⟩
  have hc' : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c } first = (none, extHOL rstate 0 s.ffi) := by
    simpa [extHOL] using hc
  intro j
  have hShiftPair := evalAddClockEq first { s with clock := c } none
    (extHOL rstate 0 s.ffi) j ⟨hc', by simp⟩
  have hShift : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c + j } first =
      (none, { extHOL rstate 0 s.ffi with clock := j }) := by
    simpa [extHOL] using hShiftPair
  have hSeqEq : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c + j } (.seq first second) =
      PanSemStateFiniteExact.evaluateHOLFiniteState
        { extHOL rstate 0 s.ffi with clock := j } second := by
    rw [evaluateHOLFiniteState_seq_line780]
    simp only [hShift]
  have hK := hffi (c + j)
  have hK' : s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c + j } (.seq first second)).2.ffi := by
    simpa [hClock] using hK
  rw [hSeqEq] at hK'
  simpa [extHOL] using hK'

theorem constFfi_ite_branch {width : Nat} {σ : Type} [NeZero width]
    (guard : ExpHOL width) (thenProgram elseProgram : ProgHOL width)
    (s : PanSemStateFiniteExact width σ) (w : BitVec width)
    (hGuard : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard =
      some (.val (.word w)))
    (hffi : ConstFfi (.ite guard thenProgram elseProgram) s) :
    ConstFfi (if w ≠ 0 then thenProgram else elseProgram) s := by
  intro k
  let state : PanSemStateFiniteExact width σ := { s with clock := k + s.clock }
  have hFromS : @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) guard =
      some (.val (.word w)) :=
    (evalBst_classical s guard).symm.trans hGuard
  have hEv : @evalHOLExact width σ ‹NeZero width› state.toExact
      (fun a => Classical.propDecidable (state.memaddrs a)) guard =
      some (.val (.word w)) := by
    have hclock := @evalHOLFinite_upd_clock_eq width σ ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) (k + s.clock) guard
    have hstateEq : ({ s with clock := k + s.clock } :
        PanSemStateFiniteExact width σ) = state := rfl
    rw [← hstateEq]
    exact hclock.trans hFromS
  have hIt := evaluateHOLFiniteState_ite state guard thenProgram elseProgram
  rw [hEv] at hIt
  dsimp only at hIt
  have hEq := hffi k
  change s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
    state (.ite guard thenProgram elseProgram)).2.ffi at hEq
  rw [hIt] at hEq
  by_cases hw : w = 0
  · have hwn : ¬ (w ≠ 0) := by simp [hw]
    have hsel : (if w ≠ 0 then thenProgram else elseProgram) = elseProgram := by
      rw [ite_eq_right hwn]
    rw [hsel]
    rw [ite_eq_left hw] at hEq
    simpa [state] using hEq
  · have hsel : (if w ≠ 0 then thenProgram else elseProgram) = thenProgram := by
      rw [ite_eq_left hw]
    rw [hsel]
    rw [ite_eq_right hw] at hEq
    simpa [state] using hEq

theorem constFfi_while_body {width : Nat} {σ : Type} [NeZero width]
    (guard : ExpHOL width) (body : ProgHOL width)
    (s : PanSemStateFiniteExact width σ) (w : BitVec width)
    (hGuard : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard =
      some (.val (.word w)))
    (hw : w ≠ 0)
    (hffi : ConstFfi (.while guard body) s) :
    ConstFfi body s := by
  intro k
  let state : PanSemStateFiniteExact width σ := { s with clock := k + s.clock }
  let stateW : PanSemStateFiniteExact width σ :=
    { s with clock := (k + 1) + s.clock }
  have hFromS : @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) guard =
      some (.val (.word w)) :=
    (evalBst_classical s guard).symm.trans hGuard
  have hGuardW : @evalHOLFinite width σ ‹NeZero width› stateW
      (fun a => Classical.propDecidable (stateW.memaddrs a)) guard =
      some (.val (.word w)) := by
    have hclock := @evalHOLFinite_upd_clock_eq width σ ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) ((k + 1) + s.clock) guard
    have hstateEq : ({ s with clock := (k + 1) + s.clock } :
        PanSemStateFiniteExact width σ) = stateW := rfl
    rw [← hstateEq]
    exact hclock.trans hFromS
  have hentry : decClockHOLFinite stateW = state := by
    unfold decClockHOLFinite state stateW
    have hclk : ((k + 1) + s.clock) - 1 = k + s.clock := by omega
    rw [hclk]
  have hffiK := hffi (k + 1)
  have hWhileEq := evaluateHOLFiniteState_while_total stateW guard body
  rw [hWhileEq] at hffiK
  have hclockW : stateW.clock ≠ 0 := by
    simp only [stateW]
    omega
  simp only [hGuardW] at hffiK
  rw [ite_eq_left hw] at hffiK
  rw [ite_eq_right hclockW] at hffiK
  rw [hentry] at hffiK
  cases hBody : evaluateHOLFiniteState state body with
  | mk res tBody =>
      rw [hBody] at hffiK
      have hFixedFfi : (fixClockHOLFinite state (res, tBody)).2.ffi = tBody.ffi :=
        rfl
      have hPref : tBody.ffi.ioEvents <+: s.ffi.ioEvents := by
        cases res with
        | none =>
            dsimp only at hffiK
            cases hRec : evaluateHOLFiniteState
                (fixClockHOLFinite state (none, tBody)).2 (.while guard body) with
            | mk rf tf =>
                rw [hRec] at hffiK
                have hMono := evaluateHOLFiniteState_ioEvents_mono
                  (.while guard body) (fixClockHOLFinite state (none, tBody)).2 rf tf hRec
                rw [hffiK]
                simpa [hFixedFfi] using hMono
        | some r =>
            cases r with
            | «continue» =>
                dsimp only at hffiK
                cases hRec : evaluateHOLFiniteState
                    (fixClockHOLFinite state
                      ((some (PanSemResultExact.continue) :
                        Option (PanSemResultExact width)), tBody)).2
                    (.while guard body) with
                | mk rf tf =>
                    rw [hRec] at hffiK
                    have hMono := evaluateHOLFiniteState_ioEvents_mono
                      (.while guard body)
                      (fixClockHOLFinite state
                        ((some (PanSemResultExact.continue) :
                          Option (PanSemResultExact width)), tBody)).2 rf tf hRec
                    rw [hffiK]
                    simpa [hFixedFfi] using hMono
            | «break» =>
                dsimp only at hffiK
                have hEq : s.ffi = (fixClockHOLFinite state
                    ((some (PanSemResultExact.break) :
                      Option (PanSemResultExact width)), tBody)).2.ffi := hffiK
                rw [hEq]
                simp [hFixedFfi]
            | error =>
                dsimp only at hffiK
                have hEq : s.ffi = (fixClockHOLFinite state
                    ((some (PanSemResultExact.error) :
                      Option (PanSemResultExact width)), tBody)).2.ffi := hffiK
                rw [hEq]
                simp [hFixedFfi]
            | timeOut =>
                dsimp only at hffiK
                have hEq : s.ffi = (fixClockHOLFinite state
                    ((some (PanSemResultExact.timeOut) :
                      Option (PanSemResultExact width)), tBody)).2.ffi := hffiK
                rw [hEq]
                simp [hFixedFfi]
            | returned value =>
                dsimp only at hffiK
                have hEq : s.ffi = (fixClockHOLFinite state
                    ((some (PanSemResultExact.returned value) :
                      Option (PanSemResultExact width)), tBody)).2.ffi := hffiK
                rw [hEq]
                simp [hFixedFfi]
            | exception exceptionId exceptionValue =>
                dsimp only at hffiK
                have hEq : s.ffi = (fixClockHOLFinite state
                    ((some (PanSemResultExact.exception exceptionId exceptionValue) :
                      Option (PanSemResultExact width)), tBody)).2.ffi := hffiK
                rw [hEq]
                simp [hFixedFfi]
            | finalFfi event =>
                dsimp only at hffiK
                have hEq : s.ffi = (fixClockHOLFinite state
                    ((some (PanSemResultExact.finalFfi event) :
                      Option (PanSemResultExact width)), tBody)).2.ffi := hffiK
                rw [hEq]
                simp [hFixedFfi]
      have hEq := evalFfiEqOfPrefix body state res tBody s.ffi hBody rfl hPref
      have hEq' : tBody.ffi = s.ffi := by simpa [state] using hEq
      exact hEq'.symm

theorem constFfi_while_recurse {width : Nat} {σ : Type} [NeZero width]
    (guard : ExpHOL width) (body : ProgHOL width)
    (s : PanSemStateFiniteExact width σ) (w : BitVec width)
    (rstate : PanBStateFiniteExact width) (m : Nat)
    (res : Option (PanSemResultExact width))
    (hRes : res = none ∨ res = some .continue)
    (hClock : s.clock = 0)
    (hGuard : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard =
      some (.val (.word w)))
    (hw : w ≠ 0)
    (hffi : ConstFfi (.while guard body) s)
    (hRet : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) body (bstHOL s) =
      (tau^[m]) (ret (.inr (res, rstate)))) :
    ConstFfi (.while guard body) (extHOL rstate 0 s.ffi) := by
  classical
  have hFromS : @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) guard =
      some (.val (.word w)) :=
    (evalBst_classical s guard).symm.trans hGuard
  obtain ⟨k, k', hAll, _, hne, _⟩ :=
    holMrecFunpowRetEvaluate body (bstHOL s) m res rstate hRet
  have hAt := hAll s.ffi
  rw [extHOL_bst_withClock] at hAt
  obtain ⟨c, hc⟩ := evalMinClock body { s with clock := k } res
    (extHOL rstate k' s.ffi) ⟨hAt, hne⟩
  have hc' : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c } body = (res, extHOL rstate 0 s.ffi) := by
    simpa [extHOL] using hc
  intro j
  let stateR : PanSemStateFiniteExact width σ := extHOL rstate 0 s.ffi
  let stateW : PanSemStateFiniteExact width σ :=
    { s with clock := c + j + 1 }
  have hShiftPair := evalAddClockEq body { s with clock := c } res
    (extHOL rstate 0 s.ffi) j ⟨hc', hne⟩
  have hShift' : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c + j } body = (res, { stateR with clock := j }) := by
    simpa [stateR, extHOL] using hShiftPair
  have hGuardW : @evalHOLFinite width σ ‹NeZero width› stateW
      (fun a => Classical.propDecidable (stateW.memaddrs a)) guard =
      some (.val (.word w)) := by
    have hclock := @evalHOLFinite_upd_clock_eq width σ ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) (c + j + 1) guard
    have hstateEq : ({ s with clock := c + j + 1 } :
        PanSemStateFiniteExact width σ) = stateW := rfl
    rw [← hstateEq]
    exact hclock.trans hFromS
  have hEntryEq : decClockHOLFinite stateW = { s with clock := c + j } := by
    unfold decClockHOLFinite stateW
    have hclk : (c + j + 1) - 1 = c + j := by omega
    rw [hclk]
  have hclockW : stateW.clock ≠ 0 := by
    simp only [stateW]
    omega
  have hffiKraw := hffi (c + j + 1)
  have hIndexClock : c + j + 1 + s.clock = c + j + 1 := by omega
  have hffiK : s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
      stateW (.while guard body)).2.ffi := by
    simpa [stateW, hIndexClock] using hffiKraw
  have hWhileEq := evaluateHOLFiniteState_while_total stateW guard body
  rw [hWhileEq] at hffiK
  simp only [hGuardW] at hffiK
  rw [ite_eq_left hw] at hffiK
  rw [ite_eq_right hclockW] at hffiK
  rw [hEntryEq] at hffiK
  rw [hShift'] at hffiK
  have hFixed : fixClockHOLFinite { s with clock := c + j }
      (res, { stateR with clock := j }) = (res, { stateR with clock := j }) := by
    simp only [fixClockHOLFinite]
    have hnot : ¬ (({ s with clock := c + j } :
        PanSemStateFiniteExact width σ).clock <
      ({ stateR with clock := j } : PanSemStateFiniteExact width σ).clock) := by
      change ¬ (c + j < j)
      omega
    rw [ite_eq_right hnot]
  rw [hFixed] at hffiK
  have hffiK' : s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
      { stateR with clock := j } (.while guard body)).2.ffi := by
    rcases hRes with hres | hres
    · subst res
      simp only at hffiK
      exact hffiK
    · subst res
      simp only at hffiK
      exact hffiK
  simpa [stateR, extHOL] using hffiK'

private theorem evalList_shift_eq {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (k : Nat) (arguments : List (ExpHOL width))
    (args : List (ValueHOL width))
    (hArgs : s.evalListHOLFinite
      (h := fun a => Classical.propDecidable (s.memaddrs a)) arguments = some args) :
    ({ s with clock := k } : PanSemStateFiniteExact width σ).evalListHOLFinite
      (h := fun a => Classical.propDecidable (s.memaddrs a)) arguments = some args := by
  have hUpd := Flapjack.EvaluateClockSubCall.evalList_upd_clock s k arguments
  simpa using hUpd.trans hArgs

private theorem ffi_emptyLocalsHOLFinite {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    (emptyLocalsHOLFinite s).ffi = s.ffi := rfl

private theorem ffi_setVarHOLFinite {width : Nat} {σ : Type} [NeZero width]
    (name : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ) :
    (setVarHOLFinite name value s).ffi = s.ffi := rfl

private theorem ffi_setGlobalHOLFinite {width : Nat} {σ : Type} [NeZero width]
    (name : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ) :
    (setGlobalHOLFinite name value s).ffi = s.ffi := rfl

private theorem ffi_setKvarHOLFinite {width : Nat} {σ : Type} [NeZero width]
    (kind : VarKind) (name : MlS) (value : ValueHOL width)
    (s : PanSemStateFiniteExact width σ) :
    (setKvarHOLFinite kind name value s).ffi = s.ffi := by
  cases kind
  · rfl
  · rfl

theorem constFfi_call_callee {width : Nat} {σ : Type} [NeZero width]
    (callType : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
    (fname : MlS) (argexps : List (ExpHOL width))
    (s : PanSemStateFiniteExact width σ) (args : List (ValueHOL width))
    (calleeProgram : ProgHOL width)
    (newLocals : HolFiniteMapExact MlS (ValueHOL width)) (returnShape : ShapeHOL)
    (hClock : s.clock = 0)
    (hArgs : s.evalListHOLFinite
      (h := fun a => Classical.propDecidable (s.memaddrs a)) argexps = some args)
    (hLook : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup fname args =
      some (calleeProgram, newLocals, returnShape))
    (hffi : ConstFfi (.call callType fname argexps) s) :
    ConstFfi calleeProgram
      (extHOL { bstHOL s with locals := newLocals } 0 s.ffi) := by
  classical
  intro j
  let stateR : PanSemStateFiniteExact width σ :=
    extHOL { bstHOL s with locals := newLocals } 0 s.ffi
  let stateCall : PanSemStateFiniteExact width σ := { s with clock := j + 1 }
  have hIdx : j + 1 + s.clock = j + 1 := by omega
  have hParent := hffi (j + 1)
  have hParent' : s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
      stateCall (.call callType fname argexps)).2.ffi := by
    simpa [stateCall, hIdx] using hParent
  have hArgsCall : stateCall.evalListHOLFinite
      (h := fun a => Classical.propDecidable (stateCall.memaddrs a)) argexps =
      some args := by
    have h := evalList_shift_eq s (j + 1) argexps args hArgs
    simpa [stateCall] using h
  have hLookCall : PanSemStateFiniteExact.lookupCodeHOLFinite stateCall.code.lookup
      fname args = some (calleeProgram, newLocals, returnShape) := by
    simpa [stateCall] using hLook
  have hClockCall : stateCall.clock ≠ 0 := by
    simp only [stateCall]
    omega
  rw [evaluateHOLFiniteState_call] at hParent'
  rw [hArgsCall] at hParent'
  dsimp only at hParent'
  rw [hLookCall] at hParent'
  dsimp only at hParent'
  rw [ite_eq_right hClockCall] at hParent'
  have hEntryEq : callEntryStateHOLFinite stateCall newLocals =
      { stateR with clock := j } := rfl
  rw [hEntryEq] at hParent'
  cases hCal : PanSemStateFiniteExact.evaluateHOLFiniteState
      { stateR with clock := j } calleeProgram with
  | mk resBody tBody =>
      rw [hCal] at hParent'
      have hEntryFfi : ({ stateR with clock := j } :
          PanSemStateFiniteExact width σ).ffi = s.ffi := rfl
      have hCalleeGoal : tBody.ffi = s.ffi := by
        cases resBody with
        | none =>
            simpa using hParent'.symm
        | some r =>
            cases r with
            | «break» =>
                simpa using hParent'.symm
            | «continue» =>
                simpa using hParent'.symm
            | error =>
                simpa [ffi_emptyLocalsHOLFinite] using hParent'.symm
            | timeOut =>
                simpa [ffi_emptyLocalsHOLFinite] using hParent'.symm
            | finalFfi event =>
                simpa [ffi_emptyLocalsHOLFinite] using hParent'.symm
            | returned value =>
                dsimp only at hParent'
                by_cases hshape : shapeEqHOL (shapeOfHOLExact value) returnShape = true
                · rw [ite_eq_left hshape] at hParent'
                  cases callType with
                  | none =>
                      simpa [emptyLocalsHOLFinite] using hParent'.symm
                  | some inner =>
                      rcases inner with ⟨kindOpt, handlerOpt⟩
                      cases kindOpt with
                      | none =>
                          simpa using hParent'.symm
                      | some binding =>
                          rcases binding with ⟨kind, name⟩
                          dsimp only at hParent'
                          by_cases hvalid :
                              isValidValueHOLExact stateCall.toExact kind name value = true
                          · rw [ite_eq_left hvalid] at hParent'
                            have h := hParent'.symm
                            rw [ffi_setKvarHOLFinite] at h
                            simpa using h
                          · rw [ite_eq_right hvalid] at hParent'
                            simpa using hParent'.symm
                · rw [ite_eq_right hshape] at hParent'
                  simpa using hParent'.symm
            | exception eid exn =>
                dsimp only at hParent'
                cases callType with
                | none =>
                    simpa [emptyLocalsHOLFinite] using hParent'.symm
                | some inner =>
                    rcases inner with ⟨returnsOpt, handlerOpt⟩
                    cases handlerOpt with
                    | none =>
                        simpa [emptyLocalsHOLFinite] using hParent'.symm
                    | some handlerInfo =>
                        rcases handlerInfo with ⟨handlerId, handlerVar, handlerProgram⟩
                        dsimp only at hParent'
                        by_cases he : eid = handlerId
                        · rw [ite_eq_left he] at hParent'
                          cases hsl : s.eshapes.lookup eid with
                          | none =>
                              have hsl' : stateCall.eshapes.lookup eid = none := hsl
                              rw [hsl'] at hParent'
                              dsimp only at hParent'
                              simpa [ffi_emptyLocalsHOLFinite] using hParent'.symm
                          | some sh =>
                              have hsl' : stateCall.eshapes.lookup eid = some sh := hsl
                              rw [hsl'] at hParent'
                              dsimp only at hParent'
                              by_cases hcond :
                                  (shapeEqHOL (shapeOfHOLExact exn) sh = true ∧
                                    isValidValueHOLExact stateCall.toExact .local
                                      handlerVar exn = true)
                              · have hcondB :
                                    (shapeEqHOL (shapeOfHOLExact exn) sh &&
                                      isValidValueHOLExact stateCall.toExact .local
                                        handlerVar exn) = true := by
                                  simp [hcond.1, hcond.2]
                                rw [ite_eq_left hcondB] at hParent'
                                cases hH : PanSemStateFiniteExact.evaluateHOLFiniteState
                                    (setVarHOLFinite handlerVar exn
                                      { tBody with locals := stateCall.locals })
                                    handlerProgram with
                                | mk resH tH =>
                                    rw [hH] at hParent'
                                    have hMonoH := evaluateHOLFiniteState_ioEvents_mono
                                      handlerProgram
                                      (setVarHOLFinite handlerVar exn
                                        { tBody with locals := stateCall.locals })
                                      resH tH hH
                                    have hPref : tBody.ffi.ioEvents <+: s.ffi.ioEvents := by
                                      rw [hParent']
                                      simpa [ffi_setVarHOLFinite] using hMonoH
                                    have hEqCal := evalFfiEqOfPrefix calleeProgram
                                      { stateR with clock := j }
                                      (some (.exception eid exn)) tBody s.ffi
                                      hCal (by rw [hEntryFfi]) hPref
                                    exact hEqCal.trans hEntryFfi
                              · have hcondB :
                                    (shapeEqHOL (shapeOfHOLExact exn) sh &&
                                      isValidValueHOLExact stateCall.toExact .local
                                        handlerVar exn) ≠ true := by
                                  intro h
                                  apply hcond
                                  simpa [Bool.and_eq_true] using h
                                rw [ite_eq_right hcondB] at hParent'
                                simpa using hParent'.symm
                        · rw [ite_eq_right he] at hParent'
                          simpa [emptyLocalsHOLFinite] using hParent'.symm
      have hGoal : (PanSemStateFiniteExact.evaluateHOLFiniteState
          { stateR with clock := j } calleeProgram).2.ffi = s.ffi := by
        rw [hCal]
        exact hCalleeGoal
      simpa [stateR, extHOL] using hGoal.symm

theorem constFfi_decCall_callee {width : Nat} {σ : Type} [NeZero width]
    (resultVariable : MlS) (shape : ShapeHOL)
    (fname : MlS) (argexps : List (ExpHOL width)) (continuation : ProgHOL width)
    (s : PanSemStateFiniteExact width σ) (args : List (ValueHOL width))
    (calleeProgram : ProgHOL width)
    (newLocals : HolFiniteMapExact MlS (ValueHOL width)) (returnShape : ShapeHOL)
    (hClock : s.clock = 0)
    (hArgs : s.evalListHOLFinite
      (h := fun a => Classical.propDecidable (s.memaddrs a)) argexps = some args)
    (hLook : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup fname args =
      some (calleeProgram, newLocals, returnShape))
    (hffi : ConstFfi (.decCall resultVariable shape fname argexps continuation) s) :
    ConstFfi calleeProgram
      (extHOL { bstHOL s with locals := newLocals } 0 s.ffi) := by
  classical
  intro j
  let stateR : PanSemStateFiniteExact width σ :=
    extHOL { bstHOL s with locals := newLocals } 0 s.ffi
  let stateCall : PanSemStateFiniteExact width σ := { s with clock := j + 1 }
  have hIdx : j + 1 + s.clock = j + 1 := by omega
  have hParent := hffi (j + 1)
  have hParent' : s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
      stateCall (.decCall resultVariable shape fname argexps continuation)).2.ffi := by
    simpa [stateCall, hIdx] using hParent
  have hArgsCall : stateCall.evalListHOLFinite
      (h := fun a => Classical.propDecidable (stateCall.memaddrs a)) argexps =
      some args := by
    have h := evalList_shift_eq s (j + 1) argexps args hArgs
    simpa [stateCall] using h
  have hLookCall : PanSemStateFiniteExact.lookupCodeHOLFinite stateCall.code.lookup
      fname args = some (calleeProgram, newLocals, returnShape) := by
    simpa [stateCall] using hLook
  have hClockCall : stateCall.clock ≠ 0 := by
    simp only [stateCall]
    omega
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_decCall_fixClockRewrite] at hParent'
  rw [hArgsCall] at hParent'
  dsimp only at hParent'
  rw [hLookCall] at hParent'
  dsimp only at hParent'
  rw [ite_eq_right hClockCall] at hParent'
  have hEntryEq : callEntryStateHOLFinite stateCall newLocals =
      { stateR with clock := j } := rfl
  rw [hEntryEq] at hParent'
  cases hCal : PanSemStateFiniteExact.evaluateHOLFiniteState
      { stateR with clock := j } calleeProgram with
  | mk resBody tBody =>
      rw [hCal] at hParent'
      have hEntryFfi : ({ stateR with clock := j } :
          PanSemStateFiniteExact width σ).ffi = s.ffi := rfl
      have hCalleeGoal : tBody.ffi = s.ffi := by
        cases resBody with
        | none =>
            simpa using hParent'.symm
        | some r =>
            cases r with
            | «break» =>
                simpa using hParent'.symm
            | «continue» =>
                simpa using hParent'.symm
            | error =>
                simpa [ffi_emptyLocalsHOLFinite] using hParent'.symm
            | timeOut =>
                simpa [ffi_emptyLocalsHOLFinite] using hParent'.symm
            | finalFfi event =>
                simpa [ffi_emptyLocalsHOLFinite] using hParent'.symm
            | exception eid exn =>
                simpa [ffi_emptyLocalsHOLFinite] using hParent'.symm
            | returned value =>
                dsimp only at hParent'
                by_cases hshape :
                    (shapeEqHOL (shapeOfHOLExact value) shape = true ∧
                      shapeEqHOL (shapeOfHOLExact value) returnShape = true)
                · have hshapeB :
                      (shapeEqHOL (shapeOfHOLExact value) shape &&
                        shapeEqHOL (shapeOfHOLExact value) returnShape) = true := by
                    simp [hshape.1, hshape.2]
                  rw [ite_eq_left hshapeB] at hParent'
                  cases hH : PanSemStateFiniteExact.evaluateHOLFiniteState
                      (setVarHOLFinite resultVariable value
                        { tBody with locals := stateCall.locals })
                      continuation with
                  | mk resH tH =>
                      rw [hH] at hParent'
                      have hMonoH := evaluateHOLFiniteState_ioEvents_mono
                        continuation
                        (setVarHOLFinite resultVariable value
                          { tBody with locals := stateCall.locals })
                        resH tH hH
                      have hPref : tBody.ffi.ioEvents <+: s.ffi.ioEvents := by
                        rw [hParent']
                        simpa [ffi_setVarHOLFinite] using hMonoH
                      have hEqCal := evalFfiEqOfPrefix calleeProgram
                        { stateR with clock := j } (some (.returned value))
                        tBody s.ffi hCal (by rw [hEntryFfi]) hPref
                      exact hEqCal.trans hEntryFfi
                · have hshapeB :
                      (shapeEqHOL (shapeOfHOLExact value) shape &&
                        shapeEqHOL (shapeOfHOLExact value) returnShape) ≠ true := by
                    intro h
                    apply hshape
                    have h' := h
                    rw [Bool.and_eq_true] at h'
                    exact ⟨h'.1, h'.2⟩
                  rw [ite_eq_right hshapeB] at hParent'
                  simpa using hParent'.symm
      have hGoal : (PanSemStateFiniteExact.evaluateHOLFiniteState
          { stateR with clock := j } calleeProgram).2.ffi = s.ffi := by
        rw [hCal]
        exact hCalleeGoal
      simpa [stateR, extHOL] using hGoal.symm

theorem constFfi_call_handler_of_exception
    {width : Nat} {σ : Type} [NeZero width]
    (callType : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
    (fname : MlS) (argexps : List (ExpHOL width))
    (s : PanSemStateFiniteExact width σ) (args : List (ValueHOL width))
    (calleeProgram : ProgHOL width)
    (newLocals : HolFiniteMapExact MlS (ValueHOL width)) (returnShape : ShapeHOL)
    (state' : PanBStateFiniteExact width) (m : Nat)
    (eid : MlS) (exn : ValueHOL width)
    (returnsOpt : Option (VarKind × MlS))
    (handlerId handlerVar : MlS) (handlerProgram : ProgHOL width) (sh : ShapeHOL)
    (hClock : s.clock = 0)
    (hArgs : s.evalListHOLFinite
      (h := fun a => Classical.propDecidable (s.memaddrs a)) argexps = some args)
    (hLook : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup fname args =
      some (calleeProgram, newLocals, returnShape))
    (hCallType : callType = some (returnsOpt, some (handlerId, handlerVar, handlerProgram)))
    (hCalRet : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) calleeProgram
        { bstHOL s with locals := newLocals } =
      (tau^[m]) (ret (.inr (some (.exception eid exn), state'))))
    (hEqId : eid = handlerId)
    (hShapeLook : s.eshapes.lookup eid = some sh)
    (hShapeEq : shapeOfHOLExact exn = sh)
    (hValid : isValidValueHOLExact s.toExact .local handlerVar exn = true)
    (hffi : ConstFfi (.call callType fname argexps) s) :
    ConstFfi handlerProgram
      (extHOL (setVarBState handlerVar exn { state' with locals := s.locals })
        0 s.ffi) := by
  classical
  let bstateCallee : PanBStateFiniteExact width :=
    { bstHOL s with locals := newLocals }
  obtain ⟨k, k', hAll, _, hne, _⟩ :=
    holMrecFunpowRetEvaluate calleeProgram bstateCallee m
      (some (.exception eid exn)) state' hCalRet
  let resC : Option (PanSemResultExact width) := some (.exception eid exn)
  have hAtRaw := hAll s.ffi
  have hExtK : extHOL bstateCallee k s.ffi =
      ({ s with clock := k, ffi := s.ffi, locals := newLocals } :
        PanSemStateFiniteExact width σ) := rfl
  rw [hExtK] at hAtRaw
  have hAt : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := k, ffi := s.ffi, locals := newLocals } calleeProgram =
      (resC, extHOL state' k' s.ffi) := hAtRaw
  obtain ⟨c, hc⟩ := evalMinClock calleeProgram
    { s with clock := k, ffi := s.ffi, locals := newLocals } resC
    (extHOL state' k' s.ffi) ⟨hAt, by simp [resC]⟩
  let stateMid : PanSemStateFiniteExact width σ := extHOL state' 0 s.ffi
  have hc' : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c, ffi := s.ffi, locals := newLocals } calleeProgram =
      (resC, stateMid) := by
    simpa [stateMid, extHOL] using hc
  intro j
  let stateH : PanSemStateFiniteExact width σ :=
    extHOL (setVarBState handlerVar exn { state' with locals := s.locals }) 0 s.ffi
  have hShiftPair := evalAddClockEq calleeProgram
    { s with clock := c, ffi := s.ffi, locals := newLocals } resC stateMid j
    ⟨hc', by simp [resC]⟩
  have hShift : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c + j, ffi := s.ffi, locals := newLocals } calleeProgram =
      (resC, { stateMid with clock := j }) := by
    simpa [stateMid, extHOL] using hShiftPair
  let stateCall : PanSemStateFiniteExact width σ := { s with clock := c + j + 1 }
  have hArgsCall : stateCall.evalListHOLFinite
      (h := fun a => Classical.propDecidable (stateCall.memaddrs a)) argexps =
      some args := by
    have h := evalList_shift_eq s (c + j + 1) argexps args hArgs
    simpa [stateCall] using h
  have hLookCall : PanSemStateFiniteExact.lookupCodeHOLFinite stateCall.code.lookup
      fname args = some (calleeProgram, newLocals, returnShape) := by
    simpa [stateCall] using hLook
  have hClockCall : stateCall.clock ≠ 0 := by
    simp only [stateCall]
    omega
  have hParent := hffi (c + j + 1)
  have hIdx : c + j + 1 + s.clock = c + j + 1 := by omega
  have hParent' : s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
      stateCall (.call callType fname argexps)).2.ffi := by
    simpa [stateCall, hIdx] using hParent
  rw [evaluateHOLFiniteState_call] at hParent'
  rw [hArgsCall] at hParent'
  dsimp only at hParent'
  rw [hLookCall] at hParent'
  dsimp only at hParent'
  rw [ite_eq_right hClockCall] at hParent'
  have hEntryEq : callEntryStateHOLFinite stateCall newLocals =
      { s with clock := c + j, ffi := s.ffi, locals := newLocals } := rfl
  rw [hEntryEq] at hParent'
  rw [hShift] at hParent'
  have hresC : resC = some (.exception eid exn) := rfl
  rw [hresC] at hParent'
  dsimp only at hParent'
  rw [hCallType] at hParent'
  dsimp only at hParent'
  rw [hEqId] at hParent'
  rw [ite_eq_left rfl] at hParent'
  have hShapeLook' : s.eshapes.lookup handlerId = some sh := by
    rw [← hEqId]
    exact hShapeLook
  have hslCall : stateCall.eshapes.lookup handlerId = some sh := by
    simpa [stateCall] using hShapeLook'
  rw [hslCall] at hParent'
  dsimp only at hParent'
  have hs : shapeEqHOL (shapeOfHOLExact exn) sh = true := by
    rw [hShapeEq]
    exact (shapeEqHOL_eq_true sh sh).mpr rfl
  have hValidCall : isValidValueHOLExact stateCall.toExact .local handlerVar exn = true := by
    have hu := Flapjack.EvaluateClockSubCall.isValid_upd_clock s (c + j + 1)
      .local handlerVar exn
    exact hu.symm.trans hValid
  have hcondB :
      (shapeEqHOL (shapeOfHOLExact exn) sh &&
        isValidValueHOLExact stateCall.toExact .local handlerVar exn) = true := by
    rw [hs]
    simp [hValidCall]
  rw [ite_eq_left hcondB] at hParent'
  let stateHandlerCall : PanSemStateFiniteExact width σ :=
    setVarHOLFinite handlerVar exn
      { stateMid with clock := j, locals := stateCall.locals }
  have hStateEq : stateHandlerCall = { stateH with clock := j } := by
    cases state' with
    | mk locals globals structs code eshapes memory memaddrs shMemaddrs be baseAddr topAddr =>
        rfl
  have hParent'' : s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
      (stateHandlerCall) handlerProgram).2.ffi := hParent'
  rw [hStateEq] at hParent''
  simpa [stateH, extHOL] using hParent''

theorem constFfi_decCall_continuation_of_returned
    {width : Nat} {σ : Type} [NeZero width]
    (resultVariable : MlS) (shape : ShapeHOL)
    (fname : MlS) (argexps : List (ExpHOL width)) (continuation : ProgHOL width)
    (s : PanSemStateFiniteExact width σ) (args : List (ValueHOL width))
    (calleeProgram : ProgHOL width)
    (newLocals : HolFiniteMapExact MlS (ValueHOL width)) (returnShape : ShapeHOL)
    (state' : PanBStateFiniteExact width) (m : Nat)
    (value : ValueHOL width)
    (hClock : s.clock = 0)
    (hArgs : s.evalListHOLFinite
      (h := fun a => Classical.propDecidable (s.memaddrs a)) argexps = some args)
    (hLook : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup fname args =
      some (calleeProgram, newLocals, returnShape))
    (hCalRet : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) calleeProgram
        { bstHOL s with locals := newLocals } =
      (tau^[m]) (ret (.inr (some (.returned value), state'))))
    (hShape1 : shapeEqHOL (shapeOfHOLExact value) shape = true)
    (hShape2 : shapeEqHOL (shapeOfHOLExact value) returnShape = true)
    (hffi : ConstFfi
      (.decCall resultVariable shape fname argexps continuation) s) :
    ConstFfi continuation
      (extHOL (setVarBState resultVariable value { state' with locals := s.locals })
        0 s.ffi) := by
  classical
  let bstateCallee : PanBStateFiniteExact width :=
    { bstHOL s with locals := newLocals }
  obtain ⟨k, k', hAll, _, hne, _⟩ :=
    holMrecFunpowRetEvaluate calleeProgram bstateCallee m
      (some (.returned value)) state' hCalRet
  let resC : Option (PanSemResultExact width) := some (.returned value)
  have hAtRaw := hAll s.ffi
  have hExtK : extHOL bstateCallee k s.ffi =
      ({ s with clock := k, ffi := s.ffi, locals := newLocals } :
        PanSemStateFiniteExact width σ) := rfl
  rw [hExtK] at hAtRaw
  have hAt : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := k, ffi := s.ffi, locals := newLocals } calleeProgram =
      (resC, extHOL state' k' s.ffi) := hAtRaw
  obtain ⟨c, hc⟩ := evalMinClock calleeProgram
    { s with clock := k, ffi := s.ffi, locals := newLocals } resC
    (extHOL state' k' s.ffi) ⟨hAt, by simp [resC]⟩
  let stateMid : PanSemStateFiniteExact width σ := extHOL state' 0 s.ffi
  have hc' : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c, ffi := s.ffi, locals := newLocals } calleeProgram =
      (resC, stateMid) := by
    simpa [stateMid, extHOL] using hc
  intro j
  let stateCont : PanSemStateFiniteExact width σ :=
    extHOL (setVarBState resultVariable value { state' with locals := s.locals })
      0 s.ffi
  have hShiftPair := evalAddClockEq calleeProgram
    { s with clock := c, ffi := s.ffi, locals := newLocals } resC stateMid j
    ⟨hc', by simp [resC]⟩
  have hShift : PanSemStateFiniteExact.evaluateHOLFiniteState
      { s with clock := c + j, ffi := s.ffi, locals := newLocals } calleeProgram =
      (resC, { stateMid with clock := j }) := by
    simpa [stateMid, extHOL] using hShiftPair
  let stateCall : PanSemStateFiniteExact width σ := { s with clock := c + j + 1 }
  have hArgsCall : stateCall.evalListHOLFinite
      (h := fun a => Classical.propDecidable (stateCall.memaddrs a)) argexps =
      some args := by
    have h := evalList_shift_eq s (c + j + 1) argexps args hArgs
    simpa [stateCall] using h
  have hLookCall : PanSemStateFiniteExact.lookupCodeHOLFinite stateCall.code.lookup
      fname args = some (calleeProgram, newLocals, returnShape) := by
    simpa [stateCall] using hLook
  have hClockCall : stateCall.clock ≠ 0 := by
    simp only [stateCall]
    omega
  have hParent := hffi (c + j + 1)
  have hIdx : c + j + 1 + s.clock = c + j + 1 := by omega
  have hParent' : s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
      stateCall (.decCall resultVariable shape fname argexps continuation)).2.ffi := by
    simpa [stateCall, hIdx] using hParent
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_decCall_fixClockRewrite] at hParent'
  rw [hArgsCall] at hParent'
  dsimp only at hParent'
  rw [hLookCall] at hParent'
  dsimp only at hParent'
  rw [ite_eq_right hClockCall] at hParent'
  have hEntryEq : callEntryStateHOLFinite stateCall newLocals =
      { s with clock := c + j, ffi := s.ffi, locals := newLocals } := rfl
  rw [hEntryEq] at hParent'
  rw [hShift] at hParent'
  have hresC : resC = some (.returned value) := rfl
  rw [hresC] at hParent'
  dsimp only at hParent'
  have hshapeB :
      (shapeEqHOL (shapeOfHOLExact value) shape &&
        shapeEqHOL (shapeOfHOLExact value) returnShape) = true := by
    simp [hShape1, hShape2]
  rw [ite_eq_left hshapeB] at hParent'
  let stateContinuationCall : PanSemStateFiniteExact width σ :=
    setVarHOLFinite resultVariable value
      { stateMid with clock := j, locals := stateCall.locals }
  have hStateEq : stateContinuationCall = { stateCont with clock := j } := by
    cases state' with
    | mk locals globals structs code eshapes memory memaddrs shMemaddrs be baseAddr topAddr =>
        rfl
  cases hH : PanSemStateFiniteExact.evaluateHOLFiniteState
      stateContinuationCall continuation with
  | mk resH tH =>
      rw [hH] at hParent'
      have hParentFfi : s.ffi = tH.ffi := by
        simpa using hParent'
      rw [hStateEq] at hH
      have hGoal : s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
          { stateCont with clock := j } continuation).2.ffi := by
        rw [hH]
        simpa using hParentFfi
      simpa [stateCont, extHOL] using hGoal

theorem visTreeTauEq {width : Nat} [NeZero width]
    {e : HolEv} {h : PanItreePayload width → HolPtree width}
    {a : HolEv} {g : PanItreePayload width → HolPtree width} {n : Nat}
    (hm : (vis e h : HolPtree width) = (tau^[n]) (vis a g)) : n = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
      rw [Function.iterate_succ_apply'] at hm
      exact absurd hm.symm (holTauNeVis (tau^[m] (vis a g)) e h)

theorem visTreeEventEq {width : Nat} [NeZero width]
    {e : HolEv} {h : PanItreePayload width → HolPtree width}
    {a : HolEv} {g : PanItreePayload width → HolPtree width} {n : Nat}
    (hm : (vis e h : HolPtree width) = (tau^[n]) (vis a g)) : e = a := by
  have hn := visTreeTauEq hm
  subst hn
  rw [Function.iterate_zero_apply] at hm
  exact (holVisInjEq.mp hm).1

theorem constFfi_seq_first {width : Nat} {σ : Type} [NeZero width]
    (first second : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (hffi : ConstFfi (.seq first second) s) :
    ConstFfi first s := by
  intro k
  let state : PanSemStateFiniteExact width σ := { s with clock := k + s.clock }
  have hffiK : s.ffi = (evaluateHOLFiniteState state (.seq first second)).2.ffi := by
    simpa [ConstFfi, state] using hffi k
  cases hFirst : evaluateHOLFiniteState state first with
  | mk res1 t1 =>
      have hSeq := evaluateHOLFiniteState_seq state first second
      rw [hSeq] at hffiK
      dsimp only at hffiK
      rw [hFirst] at hffiK
      cases res1 with
      | some r =>
          have hEq : s.ffi = t1.ffi := by
            simpa [fixClockHOLFinite] using hffiK
          simpa [state, ConstFfi, hFirst] using hEq
      | none =>
          have hffiBody : s.ffi = (evaluateHOLFiniteState
              (fixClockHOLFinite state
                ((none : Option (PanSemResultExact width)), t1)).2 second).2.ffi := by
            simpa only [fixClockHOLFinite] using hffiK
          let t1' : PanSemStateFiniteExact width σ :=
            (fixClockHOLFinite state
              ((none : Option (PanSemResultExact width)), t1)).2
          have hffiK' : s.ffi = (evaluateHOLFiniteState t1' second).2.ffi := hffiBody
          cases hSecond : evaluateHOLFiniteState t1' second with
          | mk res2 t2 =>
              rw [hSecond] at hffiK'
              have hMono1 :=
                evaluateHOLFiniteState_ioEvents_mono first state none t1 hFirst
              have hMono2 :=
                evaluateHOLFiniteState_ioEvents_mono second t1' res2 t2 hSecond
              have ht1'ev : t1'.ffi.ioEvents = t1.ffi.ioEvents := rfl
              have ht2 : t2.ffi = s.ffi := hffiK'.symm
              have hPref : t1.ffi.ioEvents <+: s.ffi.ioEvents := by
                simpa [ht1'ev, ht2] using hMono2
              have hT1eq := evalFfiEqOfPrefix first state none t1 s.ffi
                hFirst rfl hPref
              have hT1s : t1.ffi = s.ffi := by
                simpa [state] using hT1eq
              have hEq : s.ffi = t1.ffi := hT1s.symm
              simpa [state, ConstFfi, hFirst] using hEq

theorem bstHOL_extHOL {width : Nat} {σ : Type} [NeZero width]
    (state : PanBStateFiniteExact width) (clock : Nat) (ffi : HolFfiState σ) :
    bstHOL (extHOL state clock ffi) = state := rfl

theorem evalHOLFinite_eq_bst {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (e : ExpHOL width) :
    @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e =
      @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e :=
  evalExact_bstate_classical s e

private theorem panWordToBytes_eq_holByte {width : Nat} [NeZero width]
    (value : RiscV.Word width) :
    panWordToBytesHOL value false = HolByte.wordToBytes value false := by
  rw [Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenCorrect.panWordToBytes_eq_shared,
    Flapjack.Compiler.Backend.LabToTarget.sharedMemoryWordBytes_eq]

private theorem ffiNeAppendSelf {σ : Type} (ffi : HolFfiState σ) (f : σ)
    (event : HolIoEvent) :
    ffi ≠ { ffi with ffiState := f, ioEvents := ffi.ioEvents ++ [event] } := by
  intro h
  have hlen := congrArg (fun st : HolFfiState σ => st.ioEvents.length) h
  simp at hlen

private theorem oracleResultNoTrace {σ : Type} (X Y : HolOracleResult σ)
    (bytes : List (BitVec 8)) (hX : Y = X)
    (hContra : ∀ (f : σ) (l : List (BitVec 8)),
      Y = .ret f l → bytes.length = l.length → False) :
    (∃ f l, X = .ret f l ∧ bytes.length ≠ l.length) ∨ (∃ f, X = .final f) := by
  cases Y with
  | ret f l =>
      by_cases hlen : bytes.length = l.length
      · exact (hContra f l rfl hlen).elim
      · exact Or.inl ⟨f, l, by simp [hX], hlen⟩
  | final f =>
      exact Or.inr ⟨f, by simp [hX]⟩

private theorem shMemLoadSameLenRetContra {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (operation : OpSize) (kind : VarKind) (name : MlS) (address : ExpHOL width)
    (wordAddress : RiscV.Word width) (kvarWord : RiscV.Word width)
    (f : σ) (l : List (BitVec 8)) (eventBytes : List (BitVec 8))
    (hClock : s.clock = 0)
    (hConst : ConstFfi (.shMemLoad operation kind name address) s)
    (hAddr : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) address =
      some (.val (.word wordAddress)))
    (hKvar : lookupKvarBState kind name (bstHOL s) =
      some (.val (.word kvarWord)))
    (hDomainCase : (nbOpHOL operation = 0 ∧ s.shMemaddrs wordAddress) ∨
      (nbOpHOL operation ≠ 0 ∧ s.shMemaddrs (panByteAlignHOL wordAddress)))
    (hBytes : eventBytes = HolByte.wordToBytes wordAddress false)
    (hRet : s.ffi.oracle (.sharedMem HolShmemOp.mappedRead) s.ffi.ffiState
        [BitVec.ofNat 8 (nbOpHOL operation)] eventBytes = .ret f l)
    (hLen : eventBytes.length = l.length) : False := by
  classical
  have hEval0 := hConst 0
  have hstate0 : ({ s with clock := 0 + s.clock } :
      PanSemStateFiniteExact width σ) = s := by
    cases s
    simp
  rw [hstate0] at hEval0
  rw [evaluateHOLFiniteState_shMemLoad_source s operation kind name address] at hEval0
  rw [evalHOLFinite_eq_bst s address] at hEval0
  rw [hAddr] at hEval0
  rw [lookupKvarBst kind name s] at hEval0
  rw [hKvar] at hEval0
  dsimp only at hEval0
  have hne : HolFfiName.sharedMem HolShmemOp.mappedRead ≠
      HolFfiName.extCall (MlString.implode []) := by
    intro h
    cases h
  have hEvalMatched :
      s.ffi =
        (match callFFIHOL s.ffi (.sharedMem HolShmemOp.mappedRead)
            [BitVec.ofNat 8 (nbOpHOL operation)]
            (panWordToBytesHOL wordAddress false) with
          | .final event => (some (PanSemResultExact.finalFfi event),
              s.emptyLocalsHOLFinite)
          | .ret newFfi newBytes =>
              ((none : Option (PanSemResultExact width)),
                setKvarFfiHOLFinite kind name
                  (.val (.word (panWordOfBytesHOL false 0 newBytes))) s
                  newFfi)).2.ffi := by
    rcases hDomainCase with ⟨hb, hdom⟩ | ⟨hb, hdom⟩
    · simp only [shMemLoadHOLFiniteExact, ite_eq_left hb] at hEval0
      rw [ite_eq_left hdom] at hEval0
      exact hEval0
    · simp only [shMemLoadHOLFiniteExact, ite_eq_right hb] at hEval0
      rw [ite_eq_left hdom] at hEval0
      exact hEval0
  rw [panWordToBytes_eq_holByte] at hEvalMatched
  have hRet' : s.ffi.oracle (.sharedMem HolShmemOp.mappedRead) s.ffi.ffiState
      [BitVec.ofNat 8 (nbOpHOL operation)]
      (HolByte.wordToBytes wordAddress false) = .ret f l := by
    rw [← hBytes]
    exact hRet
  rw [callFFIHOL_ret _ _ _ _ _ _ hne hRet'] at hEvalMatched
  have hlen' : l.length =
      (HolByte.wordToBytes wordAddress false).length :=
    hLen.symm.trans (congrArg List.length hBytes)
  rw [ite_eq_left hlen'] at hEvalMatched
  dsimp only at hEvalMatched
  exact ffiNeAppendSelf s.ffi f
    { name := HolFfiName.sharedMem HolShmemOp.mappedRead
      configuration := [BitVec.ofNat 8 (nbOpHOL operation)]
      bytes := (HolByte.wordToBytes wordAddress false).zip l } hEvalMatched

private theorem shMemStoreSameLenRetContra {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (operation : OpSize) (address value : ExpHOL width)
    (wordAddress wordValue : RiscV.Word width)
    (f : σ) (l : List (BitVec 8)) (eventBytes : List (BitVec 8))
    (hClock : s.clock = 0)
    (hConst : ConstFfi (.shMemStore operation address value) s)
    (hAddr : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) address =
      some (.val (.word wordAddress)))
    (hValue : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) value =
      some (.val (.word wordValue)))
    (hDomainCase : (nbOpHOL operation = 0 ∧ s.shMemaddrs wordAddress) ∨
      (nbOpHOL operation ≠ 0 ∧ s.shMemaddrs (panByteAlignHOL wordAddress)))
    (hEventBytesEq :
      (if nbOpHOL operation = 0 then
        HolByte.wordToBytes wordValue false ++ HolByte.wordToBytes wordAddress false
      else
        (HolByte.wordToBytes wordValue false).take (nbOpHOL operation) ++
          HolByte.wordToBytes wordAddress false) = eventBytes)
    (hRet : s.ffi.oracle (.sharedMem HolShmemOp.mappedWrite) s.ffi.ffiState
        [BitVec.ofNat 8 (nbOpHOL operation)] eventBytes = .ret f l)
    (hLen : eventBytes.length = l.length) : False := by
  classical
  have hEval0 := hConst 0
  have hstate0 : ({ s with clock := 0 + s.clock } :
      PanSemStateFiniteExact width σ) = s := by
    cases s
    simp
  rw [hstate0] at hEval0
  rw [evaluateHOLFiniteState_shMemStore_total s operation address value] at hEval0
  dsimp only at hEval0
  rw [evalExact_bstate_classical s address,
    evalExact_bstate_classical s value] at hEval0
  rw [hAddr, hValue] at hEval0
  dsimp only at hEval0
  change s.ffi = (shMemStoreHOLExact s.toExact wordValue wordAddress
    (nbOpHOL operation)).2.ffi at hEval0
  simp only [shMemStoreHOLExact] at hEval0
  simp only [panWordToBytes_eq_holByte] at hEval0
  have hne : HolFfiName.sharedMem HolShmemOp.mappedWrite ≠
      HolFfiName.extCall (MlString.implode []) := by
    intro h
    cases h
  have hEvalMatched :
      s.ffi =
        (match callFFIHOL s.ffi (.sharedMem HolShmemOp.mappedWrite)
            [BitVec.ofNat 8 (nbOpHOL operation)]
            (if nbOpHOL operation = 0 then
              HolByte.wordToBytes wordValue false ++
                HolByte.wordToBytes wordAddress false
            else
              (HolByte.wordToBytes wordValue false).take (nbOpHOL operation) ++
                HolByte.wordToBytes wordAddress false) with
          | .final event => (some (PanSemResultExact.finalFfi event), s.toExact)
          | .ret newFfi newBytes =>
              ((none : Option (PanSemResultExact width)),
                { s.toExact with ffi := newFfi })).2.ffi := by
    rcases hDomainCase with ⟨hb, hdom⟩ | ⟨hb, hdom⟩
    · rw [ite_eq_left hb] at hEval0 ⊢
      rw [ite_eq_left hdom] at hEval0
      exact hEval0
    · rw [ite_eq_right hb] at hEval0 ⊢
      rw [ite_eq_left hdom] at hEval0
      exact hEval0
  rw [hEventBytesEq] at hEvalMatched
  have hRet' : s.ffi.oracle (.sharedMem HolShmemOp.mappedWrite) s.ffi.ffiState
      [BitVec.ofNat 8 (nbOpHOL operation)] eventBytes = .ret f l := hRet
  rw [callFFIHOL_ret _ _ _ _ _ _ hne hRet'] at hEvalMatched
  have hlen' : l.length = eventBytes.length := hLen.symm
  rw [ite_eq_left hlen'] at hEvalMatched
  dsimp only at hEvalMatched
  exact ffiNeAppendSelf s.ffi f
    { name := HolFfiName.sharedMem HolShmemOp.mappedWrite
      configuration := [BitVec.ofNat 8 (nbOpHOL operation)]
      bytes := eventBytes.zip l } hEvalMatched

private theorem extCallSameLenRetContra {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (functionName : MlS) (configuration configurationLength array arrayLength
      : ExpHOL width)
    (configurationAddress arrayAddress : RiscV.Word width)
    (configurationSize arraySize : RiscV.Word width)
    (configurationBytes arrayBytes : List (BitVec 8))
    (f : σ) (l : List (BitVec 8))
    (hClock : s.clock = 0)
    (hConst : ConstFfi (.extCall functionName configuration configurationLength
      array arrayLength) s)
    (hExpl : functionName.explode ≠ [])
    (hE1 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) configuration =
      some (.val (.word configurationAddress)))
    (hE2 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) configurationLength =
      some (.val (.word configurationSize)))
    (hE3 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) array =
      some (.val (.word arrayAddress)))
    (hE4 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) arrayLength =
      some (.val (.word arraySize)))
    (hRead1 : readBytearrayWordHOL (byteWidth := 8) configurationAddress
        configurationSize.toNat
        (@panMemLoadByteWord8HOL width ‹NeZero width› s.memory s.memaddrs
          (fun a => Classical.propDecidable (s.memaddrs a)) s.be) =
      some configurationBytes)
    (hRead2 : readBytearrayWordHOL (byteWidth := 8) arrayAddress arraySize.toNat
        (@panMemLoadByteWord8HOL width ‹NeZero width› s.memory s.memaddrs
          (fun a => Classical.propDecidable (s.memaddrs a)) s.be) =
      some arrayBytes)
    (hRet : s.ffi.oracle (.extCall functionName) s.ffi.ffiState
        configurationBytes arrayBytes = .ret f l)
    (hLen : arrayBytes.length = l.length) : False := by
  classical
  have hEval0 := hConst 0
  have hstate0 : ({ s with clock := 0 + s.clock } :
      PanSemStateFiniteExact width σ) = s := by
    cases s
    simp
  rw [hstate0] at hEval0
  rw [evaluateHOLFiniteState_extCall_source s functionName configuration
    configurationLength array arrayLength] at hEval0
  dsimp only at hEval0
  rw [evalHOLFinite_eq_bst s configuration,
    evalHOLFinite_eq_bst s configurationLength,
    evalHOLFinite_eq_bst s array,
    evalHOLFinite_eq_bst s arrayLength] at hEval0
  rw [hE1, hE2, hE3, hE4] at hEval0
  dsimp only at hEval0
  rw [hRead1, hRead2] at hEval0
  dsimp only at hEval0
  have hne : HolFfiName.extCall functionName ≠
      HolFfiName.extCall (MlString.implode []) := by
    intro h
    injection h with hname
    apply hExpl
    rw [hname]
    rfl
  have hcallVal := callFFIHOL_ret s.ffi (.extCall functionName)
    configurationBytes arrayBytes f l hne hRet
  rw [ite_eq_left hLen.symm] at hcallVal
  cases hcall : callFFIHOL s.ffi (.extCall functionName)
      configurationBytes arrayBytes with
  | final event =>
      rw [hcall] at hcallVal
      cases hcallVal
  | ret newFfi newBytes =>
      rw [hcall] at hcallVal
      injection hcallVal with hnext _
      rw [hcall] at hEval0
      dsimp only at hEval0
      rw [hnext] at hEval0
      exact ffiNeAppendSelf s.ffi f
        { name := HolFfiName.extCall functionName
          configuration := configurationBytes
          bytes := arrayBytes.zip l } hEval0

private theorem tauIterVisEq {width : Nat} [NeZero width] {n : Nat}
    {e e' : HolEv} {g g' : PanItreePayload width → HolPtree width}
    (h : (tau^[n]) (vis e g : HolPtree width) = vis e' g') :
    n = 0 ∧ e = e' := by
  have hn : n = 0 := visTreeTauEq h.symm
  subst hn
  rw [Function.iterate_zero_apply] at h
  exact ⟨rfl, (holVisInjEq.mp h).1⟩

private theorem mrecVisNoTraceAux {width : Nat} {σ : Type} [NeZero width]
    (n : Nat) (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (a : HolEv) (g : PanItreePayload width → HolPtree width)
    (X : HolOracleResult σ)
    (hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s) =
      (tau^[n]) (vis a g))
    (hConst : ConstFfi p s)
    (hClock : s.clock = 0)
    (hX : s.ffi.oracle a.1 s.ffi.ffiState a.2.1 a.2.2 = X) :
    (∃ f l, X = .ret f l ∧ a.2.2.length ≠ l.length) ∨ (∃ f, X = .final f) := by
  classical
  induction n using Nat.strongRecOn generalizing p s a g X with
  | ind n ih =>
    cases p with
    | skip =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) (MlString.implode []) (MlString.implode [])).1] at hM
        exact (retNeTauIterVis hM).elim
    | annot tag text =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) tag text).2.2.2.1] at hM
        exact (retNeTauIterVis hM).elim
    | «break» =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) (MlString.implode []) (MlString.implode [])).2.1] at hM
        exact (retNeTauIterVis hM).elim
    | «continue» =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) (MlString.implode []) (MlString.implode [])).2.2.2.2] at hM
        exact (retNeTauIterVis hM).elim
    | tick =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) (MlString.implode []) (MlString.implode [])).2.2.1] at hM
        exact (retNeTauIterVis hM).elim
    | «return» expression =>
        rw [holMrecReturn (β := HolFfiOutcome ⊕ List (BitVec 8))
          expression (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | raise exceptionId expression =>
        rw [holMrecRaise (β := HolFfiOutcome ⊕ List (BitVec 8))
          exceptionId expression (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | assign kind name value =>
        rw [holMrecAssign (β := HolFfiOutcome ⊕ List (BitVec 8))
          kind name value (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | primitive name operation arguments =>
        rw [holMrecPrimitive (β := HolFfiOutcome ⊕ List (BitVec 8))
          name operation arguments (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | store destination source =>
        rw [holMrecStore (β := HolFfiOutcome ⊕ List (BitVec 8))
          destination source (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | store32 destination source =>
        rw [holMrecStore32 (β := HolFfiOutcome ⊕ List (BitVec 8))
          destination source (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | storeByte destination source =>
        rw [holMrecStoreByte (β := HolFfiOutcome ⊕ List (BitVec 8))
          destination source (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | dec name shape initializer body =>
        rw [@holMrecDec width ‹NeZero width› name shape initializer body (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))] at hM
        cases hInit : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) initializer with
        | none =>
            simp only [hInit] at hM
            exact (retNeTauIterVis hM).elim
        | some value =>
            simp only [hInit] at hM
            cases hs : shapeEqHOL (shapeOfHOLExact value) shape with
            | false =>
                simp only [hs, Bool.false_eq_true, ite_false] at hM
                exact (retNeTauIterVis hM).elim
            | true =>
                simp only [hs, ite_true] at hM
                cases n with
                | zero =>
                    rw [Function.iterate_zero_apply] at hM
                    exact absurd hM (holTauNeVis _ a g)
                | succ m =>
                    rw [Function.iterate_succ_apply'] at hM
                    have hbind := tau_inj_eq hM
                    let K : PanItreePayload width → HolPtree width := fun x =>
                      ret (.inr (match x with
                        | .inl _ => (some .error, bstHOL s)
                        | .inr (result, state') =>
                            (result, { state' with
                              locals := PanSemStateFiniteExact.resVarHOLFinite
                                state'.locals (name, (bstHOL s).locals.lookup name) })))
                    have hbind' : holBind
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          body (setVarBState name value (bstHOL s))) K =
                        (tau^[m]) (vis a g) := by
                      exact hbind
                    rcases holBindFunpowVis
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          body (setVarBState name value (bstHOL s)))
                        K m a g hbind' with
                      ⟨gBody, hBodyVis, _⟩ | ⟨x, m', hBodyRet, hKvis, _⟩
                    · have hMbody : hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          body (bstHOL (setVarHOLFinite name value s)) =
                          (tau^[m]) (vis a gBody) := by
                        rw [bstHOL_setVar]
                        exact hBodyVis
                      have hConstBody := constFfi_dec_body name shape initializer
                        body s value hInit hs hConst
                      have hClockBody : (setVarHOLFinite name value s).clock = 0 := by
                        simp only [setVarHOLFinite, hClock]
                      have hXBody : (setVarHOLFinite name value s).ffi.oracle a.1
                          (setVarHOLFinite name value s).ffi.ffiState a.2.1 a.2.2 =
                          X := by
                        simpa [setVarHOLFinite] using hX
                      exact ih m (by omega) body (setVarHOLFinite name value s)
                        a gBody X hMbody hConstBody hClockBody hXBody
                    · simp only [K] at hKvis
                      exact (retNeTauIterVis hKvis).elim
    | seq first second =>
        rw [holMrecSeq first second (bstHOL s)] at hM
        let K : PanItreePayload width → HolPtree width := fun x =>
          match x with
          | .inl _ => ret (.inr (some .error, bstHOL s))
          | .inr (result, state') =>
              match result with
              | none =>
                  tau (holBind (hProgMrec
                      (β := HolFfiOutcome ⊕ List (BitVec 8)) second state')
                    (fun a' => ret (.inr (match a' with
                      | .inl _ => (some .error, bstHOL s)
                      | .inr answer => answer))))
              | some result => ret (.inr (some result, state'))
        change tau (holBind (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            first (bstHOL s)) K) = (tau^[n]) (vis a g) at hM
        cases n with
        | zero =>
            rw [Function.iterate_zero_apply] at hM
            exact absurd hM (holTauNeVis _ a g)
        | succ m =>
            rw [Function.iterate_succ_apply'] at hM
            have hbind := tau_inj_eq hM
            rcases holBindFunpowVis
                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  first (bstHOL s)) K m a g hbind with
              ⟨gFirst, hFirstVis, _⟩ | ⟨x, m', hFirstRet, hKvis, _⟩
            · have hConstFirst := constFfi_seq_first first second s hConst
              exact ih m (by omega) first s a gFirst X hFirstVis
                hConstFirst hClock hX
            · obtain ⟨y, hy⟩ := holMrecFunpowRetINR first (bstHOL s) m' x hFirstRet
              rw [hy] at hKvis
              rcases y with ⟨resFirst, state'⟩
              cases resFirst with
              | some res =>
                  dsimp only [K] at hKvis
                  exact (retNeTauIterVis hKvis).elim
              | none =>
                  dsimp only [K] at hKvis
                  cases hsub : m - m' with
                  | zero =>
                      rw [hsub, Function.iterate_zero_apply] at hKvis
                      exact absurd hKvis (holTauNeVis _ a g)
                  | succ j =>
                      rw [hsub, Function.iterate_succ_apply'] at hKvis
                      have hbind2 := tau_inj_eq hKvis
                      let K2 : PanItreePayload width → HolPtree width := fun a' =>
                        ret (.inr (match a' with
                          | .inl _ => (some .error, bstHOL s)
                          | .inr answer => answer))
                      have hbind2' : holBind
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            second state') K2 =
                          (tau^[j]) (vis a g) := by
                        exact hbind2
                      rcases holBindFunpowVis
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            second state') K2 j a g hbind2' with
                        ⟨gSecond, hSecondVis, _⟩ | ⟨z, j', hSecondRet, hK2vis, _⟩
                      · let s2 : PanSemStateFiniteExact width σ := extHOL state' 0 s.ffi
                        have hMSecond : hProgMrec
                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                            second (bstHOL s2) = (tau^[j]) (vis a gSecond) := by
                          simpa [s2, bstHOL_extHOL] using hSecondVis
                        have hFirstRet' : hProgMrec
                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                            first (bstHOL s) =
                            (tau^[m']) (ret (.inr (none, state'))) := by
                          simpa [hy] using hFirstRet
                        have hConstSecond := constFfi_seq_second_of_ret
                          first second s m' state' hClock hConst hFirstRet'
                        have hClockSecond : s2.clock = 0 := rfl
                        have hXSecond : s2.ffi.oracle a.1 s2.ffi.ffiState
                            a.2.1 a.2.2 = X := by
                          simpa [s2, extHOL] using hX
                        exact ih j (by omega) second s2 a gSecond X
                          hMSecond hConstSecond hClockSecond hXSecond
                      · simp only [K2] at hK2vis
                        exact (retNeTauIterVis hK2vis).elim
    | ite guard thenBranch elseBranch =>
        rw [@holMrecIf width ‹NeZero width› guard thenBranch elseBranch (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))] at hM
        cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
        | none =>
            simp only [hg] at hM
            exact (retNeTauIterVis hM).elim
        | some v =>
            simp only [hg] at hM
            cases v with
            | val wv =>
                cases wv with
                | word w =>
                    dsimp only at hM
                    let branch : ProgHOL width :=
                      if w ≠ 0 then thenBranch else elseBranch
                    let K : PanItreePayload width → HolPtree width := fun x =>
                      ret (.inr (match x with
                        | .inl _ => (some .error, bstHOL s)
                        | .inr answer => answer))
                    have hM' : tau (holBind (hProgMrec
                        (β := HolFfiOutcome ⊕ List (BitVec 8)) branch (bstHOL s)) K) =
                        (tau^[n]) (vis a g) := by
                      exact hM
                    cases n with
                    | zero =>
                        rw [Function.iterate_zero_apply] at hM'
                        exact absurd hM' (holTauNeVis _ a g)
                    | succ m =>
                        rw [Function.iterate_succ_apply'] at hM'
                        have hbind := tau_inj_eq hM'
                        rcases holBindFunpowVis
                            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              branch (bstHOL s)) K m a g hbind with
                          ⟨gBranch, hBranchVis, _⟩ |
                          ⟨x, m', hBranchRet, hKvis, _⟩
                        · have hConstBranch := constFfi_ite_branch guard
                            thenBranch elseBranch s w hg hConst
                          exact ih m (by omega) branch s a gBranch X
                            hBranchVis hConstBranch hClock hX
                        · simp only [K] at hKvis
                          exact (retNeTauIterVis hKvis).elim
            | rStruct _ =>
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                exact (retNeTauIterVis hM).elim
    | «while» guard body =>
        rw [@holMrecWhile width ‹NeZero width› guard body (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))] at hM
        cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
        | none =>
            simp only [hg] at hM
            exact (retNeTauIterVis hM).elim
        | some v =>
            simp only [hg] at hM
            cases v with
            | val wv =>
                cases wv with
                | word w =>
                    dsimp only at hM
                    by_cases hw : w = 0
                    · simp only [hw, ite_true] at hM
                      exact (retNeTauIterVis hM).elim
                    · simp only [hw, ite_false] at hM
                      let K : PanItreePayload width → HolPtree width := fun x =>
                        match x with
                        | .inl _ => ret (.inr (some .error, bstHOL s))
                        | .inr (result, state') =>
                            match result with
                            | none => tau (hProgMrec
                                (β := HolFfiOutcome ⊕ List (BitVec 8))
                                (.while guard body) state')
                            | some .break => ret (.inr (none, state'))
                            | some .continue => tau (hProgMrec
                                (β := HolFfiOutcome ⊕ List (BitVec 8))
                                (.while guard body) state')
                            | _ => ret (.inr (result, state'))
                      have hM' : tau (holBind (hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          body (bstHOL s)) K) =
                          (tau^[n]) (vis a g) := by
                        exact hM
                      cases n with
                      | zero =>
                          rw [Function.iterate_zero_apply] at hM'
                          exact absurd hM' (holTauNeVis _ a g)
                      | succ m =>
                          rw [Function.iterate_succ_apply'] at hM'
                          have hbind := tau_inj_eq hM'
                          rcases holBindFunpowVis
                              (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                body (bstHOL s)) K m a g hbind with
                            ⟨gBody, hBodyVis, _⟩ |
                            ⟨x, m', hBodyRet, hKvis, _⟩
                          · have hConstBody := constFfi_while_body guard body
                              s w hg hw hConst
                            exact ih m (by omega) body s a gBody X
                              hBodyVis hConstBody hClock hX
                          · obtain ⟨y, hy⟩ :=
                              holMrecFunpowRetINR body (bstHOL s) m' x hBodyRet
                            rw [hy] at hKvis
                            rcases y with ⟨resBody, state'⟩
                            cases resBody with
                            | none =>
                                dsimp only [K] at hKvis
                                cases hsub : m - m' with
                                | zero =>
                                    rw [hsub, Function.iterate_zero_apply] at hKvis
                                    exact absurd hKvis (holTauNeVis _ a g)
                                | succ j =>
                                    rw [hsub, Function.iterate_succ_apply'] at hKvis
                                    have hbindWhile := tau_inj_eq hKvis
                                    let s2 : PanSemStateFiniteExact width σ :=
                                      extHOL state' 0 s.ffi
                                    have hWhileVis : hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (.while guard body) (bstHOL s2) =
                                        (tau^[j]) (vis a g) := by
                                      simpa [s2, bstHOL_extHOL] using hbindWhile
                                    have hBodyRet' : hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        body (bstHOL s) =
                                        (tau^[m']) (ret (.inr (none, state'))) := by
                                      simpa [hy] using hBodyRet
                                    have hConstWhile := constFfi_while_recurse
                                      guard body s w state' m' none (Or.inl rfl)
                                      hClock hg hw hConst hBodyRet'
                                    have hClock2 : s2.clock = 0 := rfl
                                    have hX2 : s2.ffi.oracle a.1 s2.ffi.ffiState
                                        a.2.1 a.2.2 = X := by
                                      simpa [s2, extHOL] using hX
                                    exact ih j (by omega) (.while guard body) s2
                                      a g X hWhileVis hConstWhile hClock2 hX2
                            | some r =>
                                cases r with
                                | «continue» =>
                                    dsimp only [K] at hKvis
                                    cases hsub : m - m' with
                                    | zero =>
                                        rw [hsub, Function.iterate_zero_apply] at hKvis
                                        exact absurd hKvis (holTauNeVis _ a g)
                                    | succ j =>
                                        rw [hsub, Function.iterate_succ_apply'] at hKvis
                                        have hbindWhile := tau_inj_eq hKvis
                                        let s2 : PanSemStateFiniteExact width σ :=
                                          extHOL state' 0 s.ffi
                                        have hWhileVis : hProgMrec
                                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            (.while guard body) (bstHOL s2) =
                                            (tau^[j]) (vis a g) := by
                                          simpa [s2, bstHOL_extHOL] using hbindWhile
                                        have hBodyRet' : hProgMrec
                                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            body (bstHOL s) =
                                            (tau^[m'])
                                              (ret (.inr (some .continue, state'))) := by
                                          simpa [hy] using hBodyRet
                                        have hConstWhile := constFfi_while_recurse
                                          guard body s w state' m'
                                          (some .continue) (Or.inr rfl)
                                          hClock hg hw hConst hBodyRet'
                                        have hClock2 : s2.clock = 0 := rfl
                                        have hX2 : s2.ffi.oracle a.1 s2.ffi.ffiState
                                            a.2.1 a.2.2 = X := by
                                          simpa [s2, extHOL] using hX
                                        exact ih j (by omega) (.while guard body)
                                          s2 a g X hWhileVis hConstWhile hClock2 hX2
                                | «break» =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | error =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | timeOut =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | returned value =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | exception exceptionId exceptionValue =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | finalFfi event =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
            | rStruct _ =>
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                exact (retNeTauIterVis hM).elim
    | call callType functionName arguments =>
        rw [holMrecCall callType functionName arguments (bstHOL s)] at hM
        cases hm : arguments.mapM (evalBStateHOLFinite (bstHOL s)) with
        | none =>
            simp only [hm] at hM
            exact (retNeTauIterVis hM).elim
        | some args =>
            simp only [hm] at hM
            cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL
                (bstHOL s).code functionName args with
            | none =>
                simp only [hl] at hM
                exact (retNeTauIterVis hM).elim
            | some entry =>
                obtain ⟨calleeProgram, newLocals, returnShape⟩ := entry
                simp only [hl] at hM
                cases n with
                | zero =>
                    rw [Function.iterate_zero_apply] at hM
                    exact absurd hM (holTauNeVis _ a g)
                | succ m =>
                    rw [Function.iterate_succ_apply'] at hM
                    have hbind := tau_inj_eq hM
                    let K : PanItreePayload width → HolPtree width := fun x =>
                      holMrec hProgStep
                        (hHandleCallRet callType returnShape (bstHOL s) x)
                    have hmClass : arguments.mapM (fun e =>
                        @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                          e) = some args := by
                      simpa only [holMapMEvalClassical] using hm
                    have hArgs : s.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (s.memaddrs a))
                        arguments = some args := by
                      rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact,
                        evalList_bstate_classical]
                      exact hmClass
                    have hLook : PanSemStateFiniteExact.lookupCodeHOLFinite
                        s.code.lookup functionName args =
                        some (calleeProgram, newLocals, returnShape) := by
                      simpa only [lookupCodeCanonicalHOL, bstHOL] using hl
                    rcases holBindFunpowVis
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram { bstHOL s with locals := newLocals })
                        K m a g hbind with
                      ⟨gCallee, hCalleeVis, _⟩ |
                      ⟨x, m', hCalleeRet, hKvis, _⟩
                    · have hConstCallee := constFfi_call_callee callType functionName
                        arguments s args calleeProgram newLocals returnShape
                        hClock hArgs hLook hConst
                      let sCallee : PanSemStateFiniteExact width σ :=
                        extHOL { bstHOL s with locals := newLocals } 0 s.ffi
                      have hMcallee : hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram (bstHOL sCallee) =
                          (tau^[m]) (vis a gCallee) := by
                        simpa only [sCallee, bstHOL_extHOL] using hCalleeVis
                      have hClockCallee : sCallee.clock = 0 := rfl
                      have hXCallee : sCallee.ffi.oracle a.1 sCallee.ffi.ffiState
                          a.2.1 a.2.2 = X := by
                        simpa only [sCallee, extHOL] using hX
                      exact ih m (by omega) calleeProgram sCallee a gCallee X
                        hMcallee hConstCallee hClockCallee hXCallee
                    · obtain ⟨y, hy⟩ := holMrecFunpowRetINR calleeProgram
                        { bstHOL s with locals := newLocals } m' x hCalleeRet
                      rw [hy] at hKvis hCalleeRet
                      rcases y with ⟨result, state'⟩
                      dsimp only [K] at hKvis
                      rw [holMrecHandleCallRetLemma callType returnShape (bstHOL s)
                        (.inr (result, state'))] at hKvis
                      cases result with
                      | none =>
                          exact (retNeTauIterVis hKvis).elim
                      | some res =>
                          cases res with
                          | returned returnValue =>
                              dsimp only at hKvis
                              cases hs : shapeEqHOL (shapeOfHOLExact returnValue) returnShape with
                              | false =>
                                  simp only [hs] at hKvis
                                  exact (retNeTauIterVis hKvis).elim
                              | true =>
                                  simp only [hs] at hKvis
                                  cases callType with
                                  | none =>
                                      exact (retNeTauIterVis hKvis).elim
                                  | some inner =>
                                      rcases inner with ⟨kindOpt, handlerOpt⟩
                                      cases kindOpt with
                                      | none =>
                                          exact (retNeTauIterVis hKvis).elim
                                      | some binding =>
                                          rcases binding with ⟨kind, name⟩
                                          cases hv : isValidValueBState (bstHOL s)
                                              kind name returnValue with
                                          | true =>
                                              simp only [hv, ite_true] at hKvis
                                              exact (retNeTauIterVis hKvis).elim
                                          | false =>
                                              simp only [hv, Bool.false_eq_true,
                                                ite_false] at hKvis
                                              exact (retNeTauIterVis hKvis).elim
                          | exception eid exn =>
                              dsimp only at hKvis
                              cases callType with
                              | none =>
                                  exact (retNeTauIterVis hKvis).elim
                              | some inner =>
                                  rcases inner with ⟨returnsOpt, handlerOpt⟩
                                  cases handlerOpt with
                                  | none =>
                                      exact (retNeTauIterVis hKvis).elim
                                  | some handlerInfo =>
                                      rcases handlerInfo with
                                        ⟨handlerId, handlerVar, handlerProgram⟩
                                      dsimp only at hKvis
                                      by_cases he : eid = handlerId
                                      · rw [ite_eq_left he] at hKvis
                                        cases hsl : (bstHOL s).eshapes.lookup eid with
                                        | none =>
                                            simp only [hsl] at hKvis
                                            exact (retNeTauIterVis hKvis).elim
                                        | some sh =>
                                            rw [hsl] at hKvis
                                            by_cases hcond :
                                              (shapeEqHOL (shapeOfHOLExact exn) sh = true ∧
                                                isValidValueBState (bstHOL s) .local
                                                  handlerVar exn = true)
                                            · have hc1 := hcond.1
                                              have hc2 := hcond.2
                                              simp only [hc1, hc2, and_self,
                                                ite_true] at hKvis
                                              cases hrem : m - m' with
                                              | zero =>
                                                  rw [hrem, Function.iterate_zero_apply] at hKvis
                                                  exact absurd hKvis
                                                    (holTauNeVis _ a g)
                                              | succ j =>
                                                  rw [hrem, Function.iterate_succ_apply']
                                                    at hKvis
                                                  have hbindH := tau_inj_eq hKvis
                                                  let K' : PanItreePayload width → HolPtree width :=
                                                    fun x =>
                                                      holMrec hProgStep
                                                        (ret (.inr (match x with
                                                          | .inl _ => (some .error, state')
                                                          | .inr answer' => answer')))
                                                  rcases holBindFunpowVis
                                                      (hProgMrec
                                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                        handlerProgram
                                                        (setVarBState handlerVar exn
                                                          { state' with
                                                            locals := (bstHOL s).locals }))
                                                      K' j a g hbindH with
                                                    ⟨gHandler, hHandlerVis, _⟩ |
                                                    ⟨z, j', hHandlerRet, hK'vis, _⟩
                                                  · let sHandler : PanSemStateFiniteExact width σ :=
                                                      extHOL
                                                        (setVarBState handlerVar exn
                                                          { state' with locals := s.locals })
                                                        0 s.ffi
                                                    have hShapeLook :
                                                        s.eshapes.lookup eid = some sh := by
                                                      simpa only [bstHOL] using hsl
                                                    have hShapeEq : shapeOfHOLExact exn = sh :=
                                                      (shapeEqHOL_eq_true _ _).mp hc1
                                                    have hValid : isValidValueHOLExact
                                                        s.toExact .local handlerVar exn = true := by
                                                      rw [← isValidValueHOLFinite_eq]
                                                      rw [isValidValueBst]
                                                      exact hc2
                                                    have hConstHandler :=
                                                      constFfi_call_handler_of_exception
                                                        (callType := some (returnsOpt,
                                                          some (handlerId, handlerVar,
                                                            handlerProgram)))
                                                        (fname := functionName)
                                                        (argexps := arguments) (s := s)
                                                        (args := args)
                                                        (calleeProgram := calleeProgram)
                                                        (newLocals := newLocals)
                                                        (returnShape := returnShape)
                                                        (state' := state') (m := m')
                                                        (eid := eid) (exn := exn)
                                                        (returnsOpt := returnsOpt)
                                                        (handlerId := handlerId)
                                                        (handlerVar := handlerVar)
                                                        (handlerProgram := handlerProgram)
                                                        (sh := sh)
                                                        hClock hArgs hLook rfl hCalleeRet
                                                        he hShapeLook hShapeEq hValid hConst
                                                    have hbstHandler : bstHOL sHandler =
                                                        setVarBState handlerVar exn
                                                          { state' with locals := s.locals } := rfl
                                                    have hMHandler : hProgMrec
                                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                        handlerProgram (bstHOL sHandler) =
                                                        (tau^[j]) (vis a gHandler) := by
                                                      rw [hbstHandler]
                                                      exact hHandlerVis
                                                    have hClockHandler : sHandler.clock = 0 := rfl
                                                    have hXHandler : sHandler.ffi.oracle a.1
                                                        sHandler.ffi.ffiState a.2.1 a.2.2 =
                                                        X := by
                                                      simpa only [sHandler, extHOL] using hX
                                                    exact ih j (by omega) handlerProgram
                                                      sHandler a gHandler X hMHandler
                                                      hConstHandler hClockHandler hXHandler
                                                  · simp only [K', holMrec_simps_ret] at hK'vis
                                                    exact (retNeTauIterVis hK'vis).elim
                                            · have hneg :
                                                  ¬ (shapeEqHOL (shapeOfHOLExact exn) sh = true ∧
                                                    isValidValueBState (bstHOL s) .local
                                                      handlerVar exn = true) := hcond
                                              simp only [hneg, ite_false] at hKvis
                                              exact (retNeTauIterVis hKvis).elim
                                      · rw [ite_eq_right he] at hKvis
                                        exact (retNeTauIterVis hKvis).elim
                          | error =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | timeOut =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | «break» =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | «continue» =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | finalFfi event =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
    | decCall resultVariable shape functionName arguments continuation =>
        rw [holMrecDecCall resultVariable shape functionName arguments continuation
          (bstHOL s)] at hM
        cases hm : arguments.mapM (evalBStateHOLFinite (bstHOL s)) with
        | none =>
            simp only [hm] at hM
            exact (retNeTauIterVis hM).elim
        | some args =>
            simp only [hm] at hM
            cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL
                (bstHOL s).code functionName args with
            | none =>
                simp only [hl] at hM
                exact (retNeTauIterVis hM).elim
            | some entry =>
                obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
                simp only [hl] at hM
                cases n with
                | zero =>
                    rw [Function.iterate_zero_apply] at hM
                    exact absurd hM (holTauNeVis _ a g)
                | succ m =>
                    rw [Function.iterate_succ_apply'] at hM
                    have hbind := tau_inj_eq hM
                    let K : PanItreePayload width → HolPtree width := fun x =>
                      holMrec hProgStep
                        (hHandleDecCallRet resultVariable shape continuation
                          resultShape (bstHOL s) x)
                    have hmClass : arguments.mapM (fun e =>
                        @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                          e) = some args := by
                      simpa only [holMapMEvalClassical] using hm
                    have hArgs : s.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (s.memaddrs a))
                        arguments = some args := by
                      rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact,
                        evalList_bstate_classical]
                      exact hmClass
                    have hLook : PanSemStateFiniteExact.lookupCodeHOLFinite
                        s.code.lookup functionName args =
                        some (calleeProgram, newLocals, resultShape) := by
                      simpa only [lookupCodeCanonicalHOL, bstHOL] using hl
                    rcases holBindFunpowVis
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram { bstHOL s with locals := newLocals })
                        K m a g hbind with
                      ⟨gCallee, hCalleeVis, _⟩ |
                      ⟨x, m', hCalleeRet, hKvis, _⟩
                    · have hConstCallee := constFfi_decCall_callee
                        (resultVariable := resultVariable) (shape := shape)
                        (fname := functionName) (argexps := arguments)
                        (continuation := continuation) (s := s) (args := args)
                        (calleeProgram := calleeProgram) (newLocals := newLocals)
                        (returnShape := resultShape) hClock hArgs hLook hConst
                      let sCallee : PanSemStateFiniteExact width σ :=
                        extHOL { bstHOL s with locals := newLocals } 0 s.ffi
                      have hMcallee : hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram (bstHOL sCallee) =
                          (tau^[m]) (vis a gCallee) := by
                        simpa only [sCallee, bstHOL_extHOL] using hCalleeVis
                      have hClockCallee : sCallee.clock = 0 := rfl
                      have hXCallee : sCallee.ffi.oracle a.1 sCallee.ffi.ffiState
                          a.2.1 a.2.2 = X := by
                        simpa only [sCallee, extHOL] using hX
                      exact ih m (by omega) calleeProgram sCallee a gCallee X
                        hMcallee hConstCallee hClockCallee hXCallee
                    · obtain ⟨y, hy⟩ := holMrecFunpowRetINR calleeProgram
                        { bstHOL s with locals := newLocals } m' x hCalleeRet
                      rw [hy] at hKvis hCalleeRet
                      rcases y with ⟨result, state'⟩
                      dsimp only [K] at hKvis
                      rw [holMrecHandleDecCallRetLemma resultVariable shape
                        continuation resultShape (bstHOL s)
                        (.inr (result, state'))] at hKvis
                      cases result with
                      | none =>
                          exact (retNeTauIterVis hKvis).elim
                      | some res =>
                          cases res with
                          | returned returnValue =>
                              dsimp only at hKvis
                              by_cases hc :
                                (shapeEqHOL (shapeOfHOLExact returnValue) shape = true ∧
                                  shapeEqHOL (shapeOfHOLExact returnValue) resultShape =
                                    true)
                              · rw [ite_eq_left hc] at hKvis
                                cases hrem : m - m' with
                                | zero =>
                                    rw [hrem, Function.iterate_zero_apply] at hKvis
                                    exact absurd hKvis (holTauNeVis _ a g)
                                | succ j =>
                                    rw [hrem, Function.iterate_succ_apply']
                                      at hKvis
                                    have hbindH := tau_inj_eq hKvis
                                    let K' : PanItreePayload width → HolPtree width :=
                                      fun x =>
                                        holMrec hProgStep
                                          (ret (.inr (match x with
                                            | .inl _ => (some .error, state')
                                            | .inr (result, state'') =>
                                                (result, { state'' with
                                                  locals :=
                                                    PanSemStateFiniteExact.resVarHOLFinite
                                                      state''.locals
                                                      (resultVariable,
                                                        (bstHOL s).locals.lookup
                                                          resultVariable) }))))
                                    rcases holBindFunpowVis
                                        (hProgMrec
                                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          continuation
                                          (setVarBState resultVariable returnValue
                                            { state' with locals := (bstHOL s).locals }))
                                        K' j a g hbindH with
                                      ⟨gCont, hContVis, _⟩ |
                                      ⟨z, j', hContRet, hK'vis, _⟩
                                    · let sCont : PanSemStateFiniteExact width σ :=
                                        extHOL
                                          (setVarBState resultVariable returnValue
                                            { state' with locals := s.locals })
                                          0 s.ffi
                                      have hConstCont :=
                                        constFfi_decCall_continuation_of_returned
                                          (resultVariable := resultVariable)
                                          (shape := shape) (fname := functionName)
                                          (argexps := arguments)
                                          (continuation := continuation) (s := s)
                                          (args := args)
                                          (calleeProgram := calleeProgram)
                                          (newLocals := newLocals)
                                          (returnShape := resultShape)
                                          (state' := state') (m := m')
                                          (value := returnValue)
                                          hClock hArgs hLook hCalleeRet hc.1 hc.2 hConst
                                      have hbstCont : bstHOL sCont =
                                          setVarBState resultVariable returnValue
                                            { state' with locals := s.locals } := rfl
                                      have hMCont : hProgMrec
                                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          continuation (bstHOL sCont) =
                                          (tau^[j]) (vis a gCont) := by
                                        rw [hbstCont]
                                        exact hContVis
                                      have hClockCont : sCont.clock = 0 := rfl
                                      have hXCont : sCont.ffi.oracle a.1
                                          sCont.ffi.ffiState a.2.1 a.2.2 = X := by
                                        simpa only [sCont, extHOL] using hX
                                      exact ih j (by omega) continuation sCont a gCont X
                                        hMCont hConstCont hClockCont hXCont
                                    · simp only [K', holMrec_simps_ret] at hK'vis
                                      exact (retNeTauIterVis hK'vis).elim
                              · rw [ite_eq_right hc] at hKvis
                                exact (retNeTauIterVis hKvis).elim
                          | error =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | timeOut =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | «break» =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | «continue» =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | exception exceptionId exceptionValue =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | finalFfi event =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
    | shMemLoad operation kind name address =>
        rw [holMrecShMemLoad operation kind name address (bstHOL s)] at hM
        cases ha : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) address with
        | none =>
            simp only [ha] at hM
            exact (retNeTauIterVis hM).elim
        | some addressValue =>
            simp only [ha] at hM
            cases addressValue with
            | val wordValue =>
                cases wordValue with
                | word wordAddress =>
                    cases hk : lookupKvarBState kind name (bstHOL s) with
                    | none =>
                        simp only [hk] at hM
                        exact (retNeTauIterVis hM).elim
                    | some kvarValue =>
                        simp only [hk] at hM
                        cases kvarValue with
                        | val wordValue =>
                            cases wordValue with
                            | word kvarWord =>
                                dsimp only at hM
                                by_cases hb : nbOpHOL operation = 0
                                · rw [ite_eq_left hb] at hM
                                  by_cases hdom : (bstHOL s).shMemaddrs wordAddress
                                  · rw [ite_eq_left hdom] at hM
                                    have hev : (HolFfiName.sharedMem HolShmemOp.mappedRead,
                                        [(0 : BitVec 8)],
                                        HolByte.wordToBytes wordAddress false) = a :=
                                      visTreeEventEq hM
                                    have hXEvent : s.ffi.oracle
                                        (HolFfiName.sharedMem HolShmemOp.mappedRead)
                                        s.ffi.ffiState [(0 : BitVec 8)]
                                        (HolByte.wordToBytes wordAddress false) = X := by
                                      have h := hX
                                      rw [← hev] at h
                                      simpa using h
                                    have hres := oracleResultNoTrace X
                                      (s.ffi.oracle
                                        (HolFfiName.sharedMem HolShmemOp.mappedRead)
                                        s.ffi.ffiState [(0 : BitVec 8)]
                                        (HolByte.wordToBytes wordAddress false))
                                      (HolByte.wordToBytes wordAddress false)
                                      hXEvent (by
                                        intro f l hY hlen
                                        have hzero : BitVec.ofNat 8 0 = (0 : BitVec 8) := by
                                          decide
                                        have hconf : [BitVec.ofNat 8 (nbOpHOL operation)] =
                                            [(0 : BitVec 8)] := by
                                          rw [hb]
                                          exact congrArg (fun x => [x]) hzero
                                        rw [hconf.symm] at hY
                                        exact shMemLoadSameLenRetContra s operation kind name
                                          address wordAddress kvarWord f l
                                          (HolByte.wordToBytes wordAddress false) hClock hConst
                                          ha hk
                                          (Or.inl ⟨hb,
                                            show s.shMemaddrs wordAddress from hdom⟩)
                                          rfl hY hlen)
                                    simpa only [← hev] using hres
                                  · rw [ite_eq_right hdom] at hM
                                    exact (retNeTauIterVis hM).elim
                                · rw [ite_eq_right hb] at hM
                                  by_cases hdom :
                                      (bstHOL s).shMemaddrs (panByteAlignHOL wordAddress)
                                  · rw [ite_eq_left hdom] at hM
                                    have hev : (HolFfiName.sharedMem HolShmemOp.mappedRead,
                                        [BitVec.ofNat 8 (nbOpHOL operation)],
                                        HolByte.wordToBytes wordAddress false) = a :=
                                      visTreeEventEq hM
                                    have hXEvent : s.ffi.oracle
                                        (HolFfiName.sharedMem HolShmemOp.mappedRead)
                                        s.ffi.ffiState
                                        [BitVec.ofNat 8 (nbOpHOL operation)]
                                        (HolByte.wordToBytes wordAddress false) = X := by
                                      have h := hX
                                      rw [← hev] at h
                                      simpa using h
                                    have hres := oracleResultNoTrace X
                                      (s.ffi.oracle
                                        (HolFfiName.sharedMem HolShmemOp.mappedRead)
                                        s.ffi.ffiState
                                        [BitVec.ofNat 8 (nbOpHOL operation)]
                                        (HolByte.wordToBytes wordAddress false))
                                      (HolByte.wordToBytes wordAddress false)
                                      hXEvent (by
                                        intro f l hY hlen
                                        exact shMemLoadSameLenRetContra s operation kind name
                                          address wordAddress kvarWord f l
                                          (HolByte.wordToBytes wordAddress false) hClock hConst
                                          ha hk
                                          (Or.inr ⟨hb,
                                            show s.shMemaddrs (panByteAlignHOL wordAddress)
                                              from hdom⟩)
                                          rfl hY hlen)
                                    simpa only [← hev] using hres
                                  · rw [ite_eq_right hdom] at hM
                                    exact (retNeTauIterVis hM).elim
                        | rStruct _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
                        | nStruct _ _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
            | rStruct _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
    | shMemStore operation address value =>
        rw [holMrecShMemStore operation address value (bstHOL s)] at hM
        cases ha : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) address with
        | none =>
            simp only [ha] at hM
            exact (retNeTauIterVis hM).elim
        | some addressValue =>
            simp only [ha] at hM
            cases addressValue with
            | val wordValue =>
                cases wordValue with
                | word wordAddress =>
                    cases hv : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) value with
                    | none =>
                        simp only [hv] at hM
                        exact (retNeTauIterVis hM).elim
                    | some valueValue =>
                        simp only [hv] at hM
                        cases valueValue with
                        | val wordValue =>
                            cases wordValue with
                            | word wordValue =>
                                dsimp only at hM
                                by_cases hb : nbOpHOL operation = 0
                                · rw [ite_eq_left hb] at hM
                                  by_cases hdom : (bstHOL s).shMemaddrs wordAddress
                                  · rw [ite_eq_left hdom] at hM
                                    let eventBytes :=
                                      HolByte.wordToBytes wordValue false ++
                                        HolByte.wordToBytes wordAddress false
                                    have hev : (HolFfiName.sharedMem HolShmemOp.mappedWrite,
                                        [(0 : BitVec 8)], eventBytes) = a :=
                                      visTreeEventEq (width := width) (by
                                        simpa only [eventBytes] using hM)
                                    have hXEvent : s.ffi.oracle
                                        (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                                        s.ffi.ffiState [(0 : BitVec 8)] eventBytes = X := by
                                      have h := hX
                                      rw [← hev] at h
                                      simpa using h
                                    have hres := oracleResultNoTrace X
                                      (s.ffi.oracle
                                        (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                                        s.ffi.ffiState [(0 : BitVec 8)] eventBytes)
                                      eventBytes hXEvent (by
                                        intro f l hY hlen
                                        have hzero : BitVec.ofNat 8 0 = (0 : BitVec 8) := by
                                          decide
                                        have hconf : [BitVec.ofNat 8 (nbOpHOL operation)] =
                                            [(0 : BitVec 8)] := by
                                          rw [hb]
                                          exact congrArg (fun x => [x]) hzero
                                        rw [hconf.symm] at hY
                                        exact shMemStoreSameLenRetContra s operation address
                                          value wordAddress wordValue f l eventBytes hClock
                                          hConst ha hv
                                          (Or.inl ⟨hb,
                                            show s.shMemaddrs wordAddress from hdom⟩)
                                          (by rw [ite_eq_left hb]) hY hlen)
                                    simpa only [← hev] using hres
                                  · rw [ite_eq_right hdom] at hM
                                    exact (retNeTauIterVis hM).elim
                                · rw [ite_eq_right hb] at hM
                                  by_cases hdom :
                                      (bstHOL s).shMemaddrs (panByteAlignHOL wordAddress)
                                  · rw [ite_eq_left hdom] at hM
                                    let eventBytes :=
                                      (HolByte.wordToBytes wordValue false).take
                                          (nbOpHOL operation) ++
                                        HolByte.wordToBytes wordAddress false
                                    have hev : (HolFfiName.sharedMem HolShmemOp.mappedWrite,
                                        [BitVec.ofNat 8 (nbOpHOL operation)],
                                        eventBytes) = a :=
                                      visTreeEventEq (width := width) (by
                                        simpa only [eventBytes] using hM)
                                    have hXEvent : s.ffi.oracle
                                        (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                                        s.ffi.ffiState
                                        [BitVec.ofNat 8 (nbOpHOL operation)]
                                        eventBytes = X := by
                                      have h := hX
                                      rw [← hev] at h
                                      simpa using h
                                    have hres := oracleResultNoTrace X
                                      (s.ffi.oracle
                                        (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                                        s.ffi.ffiState
                                        [BitVec.ofNat 8 (nbOpHOL operation)]
                                        eventBytes)
                                      eventBytes hXEvent (by
                                        intro f l hY hlen
                                        exact shMemStoreSameLenRetContra s operation address
                                          value wordAddress wordValue f l eventBytes hClock
                                          hConst ha hv
                                          (Or.inr ⟨hb,
                                            show s.shMemaddrs (panByteAlignHOL wordAddress)
                                              from hdom⟩)
                                          (by rw [ite_eq_right hb]) hY hlen)
                                    simpa only [← hev] using hres
                                  · rw [ite_eq_right hdom] at hM
                                    exact (retNeTauIterVis hM).elim
                        | rStruct _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
                        | nStruct _ _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
            | rStruct _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
    | extCall functionName configuration configurationLength array arrayLength =>
        rw [holMrecExtCall functionName configuration configurationLength array
          arrayLength (bstHOL s)] at hM
        cases h1 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) configuration with
        | none =>
            simp only [h1] at hM
            exact (retNeTauIterVis hM).elim
        | some v1 =>
            simp only [h1] at hM
            cases v1 with
            | val w1 =>
                cases w1 with
                | word configurationAddress =>
                    cases h2 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                        configurationLength with
                    | none =>
                        simp only [h2] at hM
                        exact (retNeTauIterVis hM).elim
                    | some v2 =>
                        simp only [h2] at hM
                        cases v2 with
                        | val w2 =>
                            cases w2 with
                            | word configurationSize =>
                                cases h3 : @evalBStateHOLFinite width ‹NeZero width›
                                    (bstHOL s)
                                    (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                                    array with
                                | none =>
                                    simp only [h3] at hM
                                    exact (retNeTauIterVis hM).elim
                                | some v3 =>
                                    simp only [h3] at hM
                                    cases v3 with
                                    | val w3 =>
                                        cases w3 with
                                        | word arrayAddress =>
                                            cases h4 : @evalBStateHOLFinite width ‹NeZero width›
                                                (bstHOL s)
                                                (fun a =>
                                                  Classical.propDecidable ((bstHOL s).memaddrs a))
                                                arrayLength with
                                            | none =>
                                                simp only [h4] at hM
                                                exact (retNeTauIterVis hM).elim
                                            | some v4 =>
                                                simp only [h4] at hM
                                                cases v4 with
                                                | val w4 =>
                                                    cases w4 with
                                                    | word arraySize =>
                                                        dsimp only at hM
                                                        cases hr1 : readBytearrayWordHOL
                                                            (byteWidth := 8)
                                                            configurationAddress
                                                            configurationSize.toNat
                                                            (@panMemLoadByteWord8HOL width
                                                              ‹NeZero width›
                                                              (bstHOL s).memory
                                                              (bstHOL s).memaddrs
                                                              (fun a => Classical.propDecidable
                                                                ((bstHOL s).memaddrs a))
                                                              (bstHOL s).be) with
                                                        | none =>
                                                            simp only [hr1] at hM
                                                            exact (retNeTauIterVis hM).elim
                                                        | some configurationBytes =>
                                                            simp only [hr1] at hM
                                                            cases hr2 : readBytearrayWordHOL
                                                                (byteWidth := 8) arrayAddress
                                                                arraySize.toNat
                                                                (@panMemLoadByteWord8HOL width
                                                                  ‹NeZero width›
                                                                  (bstHOL s).memory
                                                                  (bstHOL s).memaddrs
                                                                  (fun a =>
                                                                    Classical.propDecidable
                                                                      ((bstHOL s).memaddrs a))
                                                                  (bstHOL s).be) with
                                                            | none =>
                                                                simp only [hr2] at hM
                                                                exact (retNeTauIterVis hM).elim
                                                            | some arrayBytes =>
                                                                simp only [hr2] at hM
                                                                by_cases hExpl :
                                                                    functionName.explode ≠ []
                                                                · rw [ite_eq_left hExpl] at hM
                                                                  have hev :
                                                                      (HolFfiName.extCall
                                                                          functionName,
                                                                        configurationBytes,
                                                                        arrayBytes) = a :=
                                                                    visTreeEventEq (width := width)
                                                                      (by
                                                                        simpa only [HolEv]
                                                                          using hM)
                                                                  have hXEvent : s.ffi.oracle
                                                                      (.extCall functionName)
                                                                      s.ffi.ffiState
                                                                      configurationBytes
                                                                      arrayBytes = X := by
                                                                    have h := hX
                                                                    rw [← hev] at h
                                                                    simpa using h
                                                                  have hRead1Full :
                                                                      readBytearrayWordHOL
                                                                        (byteWidth := 8)
                                                                      configurationAddress
                                                                      configurationSize.toNat
                                                                      (@panMemLoadByteWord8HOL width
                                                                        ‹NeZero width› s.memory
                                                                        s.memaddrs
                                                                        (fun a =>
                                                                          Classical.propDecidable
                                                                            (s.memaddrs a))
                                                                        s.be) =
                                                                      some configurationBytes := by
                                                                    dsimp only [bstHOL] at hr1
                                                                    exact hr1
                                                                  have hRead2Full :
                                                                      readBytearrayWordHOL
                                                                        (byteWidth := 8)
                                                                      arrayAddress arraySize.toNat
                                                                      (@panMemLoadByteWord8HOL width
                                                                        ‹NeZero width› s.memory
                                                                        s.memaddrs
                                                                        (fun a =>
                                                                          Classical.propDecidable
                                                                            (s.memaddrs a))
                                                                        s.be) =
                                                                      some arrayBytes := by
                                                                    dsimp only [bstHOL] at hr2
                                                                    exact hr2
                                                                  have hres := oracleResultNoTrace X
                                                                    (s.ffi.oracle
                                                                      (.extCall functionName)
                                                                      s.ffi.ffiState
                                                                      configurationBytes arrayBytes)
                                                                    arrayBytes hXEvent (by
                                                                      intro f l hY hlen
                                                                      exact
                                                                        extCallSameLenRetContra
                                                                          s functionName
                                                                          configuration
                                                                          configurationLength
                                                                          array arrayLength
                                                                          configurationAddress
                                                                          arrayAddress
                                                                          configurationSize
                                                                          arraySize
                                                                          configurationBytes
                                                                          arrayBytes f l hClock
                                                                          hConst hExpl h1 h2 h3 h4
                                                                          hRead1Full hRead2Full hY
                                                                          hlen)
                                                                  simpa only [← hev] using hres
                                                                · rw [ite_eq_right hExpl] at hM
                                                                  exact (retNeTauIterVis hM).elim
                                                | rStruct _ =>
                                                    dsimp only at hM
                                                    exact (retNeTauIterVis hM).elim
                                                | nStruct _ _ =>
                                                    dsimp only at hM
                                                    exact (retNeTauIterVis hM).elim
                                    | rStruct _ =>
                                        dsimp only at hM
                                        exact (retNeTauIterVis hM).elim
                                    | nStruct _ _ =>
                                        dsimp only at hM
                                        exact (retNeTauIterVis hM).elim
                        | rStruct _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
                        | nStruct _ _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
            | rStruct _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim

/-- HOL `mrec_Vis_no_trace_lemma`
    (`cakeml/pancake/proofs/pan_itreeEquivProofScript.sml:1481`): if the
    `mrec` tree reaches a `Vis` after finitely many `Tau` steps while every
    evaluation keeps the FFI event log constant, then the oracle result at the
    visible event either is final or returns a length-changing byte list. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml"
  "mrec_Vis_no_trace_lemma" 1481 (words_as_type_indexed_bitvec)]
theorem holMrecVisNoTraceLemma {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (n : Nat) (a : HolEv) (g : PanItreePayload width → HolPtree width)
    (fs : HolFst σ) (X : HolOracleResult σ)
    (h : @hProgMrec width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
          p (bstHOL s) =
        (tau^[n]) (vis a g) ∧
      (∀ k : Nat, s.ffi.ioEvents =
        (PanSemStateFiniteExact.evaluateHOLFiniteState
          { s with clock := k + s.clock } p).2.ffi.ioEvents) ∧
      fs.1 = s.ffi.oracle ∧
      fs.2 = s.ffi.ffiState ∧
      s.clock = 0 ∧
      fs.1 a.1 fs.2 a.2.1 a.2.2 = X) :
    (∃ (f : σ) (l : List (BitVec 8)),
      X = .ret f l ∧ a.2.2.length ≠ l.length) ∨
      ∃ (f : HolFfiOutcome), X = .final f := by
  rcases h with ⟨hM, hEvents, hOracle, hStateEq, hClock, hX⟩
  have hConst : ConstFfi p s := by
    intro k
    let state0 : PanSemStateFiniteExact width σ :=
      { s with clock := k + s.clock }
    cases hEval : PanSemStateFiniteExact.evaluateHOLFiniteState state0 p with
    | mk res t =>
        have hIo0 := hEvents k
        change s.ffi.ioEvents =
          (PanSemStateFiniteExact.evaluateHOLFiniteState state0 p).2.ffi.ioEvents
          at hIo0
        rw [hEval] at hIo0
        have hIo : state0.ffi.ioEvents = t.ffi.ioEvents := by
          simpa [state0] using hIo0
        have hffi := evalFfiEqOfIoEvents p state0 res t hEval hIo
        simpa [state0] using hffi.symm
  have hX' : s.ffi.oracle a.1 s.ffi.ffiState a.2.1 a.2.2 = X := by
    rw [← hOracle, ← hStateEq]
    exact hX
  exact mrecVisNoTraceAux n p s a g X hM hConst hClock hX'

end Flapjack
