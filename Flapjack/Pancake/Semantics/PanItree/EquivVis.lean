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

private def ConstFfi {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ) : Prop :=
  ∀ k, s.ffi = (PanSemStateFiniteExact.evaluateHOLFiniteState
    { s with clock := k + s.clock } p).2.ffi

private theorem constFfi_dec_body {width : Nat} {σ : Type} [NeZero width]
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

private theorem retNeTauIterVis {width : Nat} [NeZero width]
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

private theorem constFfi_seq_second_of_ret {width : Nat} {σ : Type} [NeZero width]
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

private theorem constFfi_ite_branch {width : Nat} {σ : Type} [NeZero width]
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
      rw [if_neg hwn]
    rw [hsel]
    rw [if_pos hw] at hEq
    simpa [state] using hEq
  · have hsel : (if w ≠ 0 then thenProgram else elseProgram) = thenProgram := by
      rw [if_pos hw]
    rw [hsel]
    rw [if_neg hw] at hEq
    simpa [state] using hEq

private theorem constFfi_while_body {width : Nat} {σ : Type} [NeZero width]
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
  rw [if_pos hw] at hffiK
  rw [if_neg hclockW] at hffiK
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

private theorem constFfi_while_recurse {width : Nat} {σ : Type} [NeZero width]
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
  rw [if_pos hw] at hffiK
  rw [if_neg hclockW] at hffiK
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
    rw [if_neg hnot]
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

private theorem constFfi_call_callee {width : Nat} {σ : Type} [NeZero width]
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
  rw [if_neg hClockCall] at hParent'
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
                · rw [if_pos hshape] at hParent'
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
                          · rw [if_pos hvalid] at hParent'
                            have h := hParent'.symm
                            rw [ffi_setKvarHOLFinite] at h
                            simpa using h
                          · rw [if_neg hvalid] at hParent'
                            simpa using hParent'.symm
                · rw [if_neg hshape] at hParent'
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
                        · rw [if_pos he] at hParent'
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
                                rw [if_pos hcondB] at hParent'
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
                                rw [if_neg hcondB] at hParent'
                                simpa using hParent'.symm
                        · rw [if_neg he] at hParent'
                          simpa [emptyLocalsHOLFinite] using hParent'.symm
      have hGoal : (PanSemStateFiniteExact.evaluateHOLFiniteState
          { stateR with clock := j } calleeProgram).2.ffi = s.ffi := by
        rw [hCal]
        exact hCalleeGoal
      simpa [stateR, extHOL] using hGoal.symm

private theorem constFfi_decCall_callee {width : Nat} {σ : Type} [NeZero width]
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
  rw [if_neg hClockCall] at hParent'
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
                  rw [if_pos hshapeB] at hParent'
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
                  rw [if_neg hshapeB] at hParent'
                  simpa using hParent'.symm
      have hGoal : (PanSemStateFiniteExact.evaluateHOLFiniteState
          { stateR with clock := j } calleeProgram).2.ffi = s.ffi := by
        rw [hCal]
        exact hCalleeGoal
      simpa [stateR, extHOL] using hGoal.symm

private theorem constFfi_call_handler_of_exception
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
  rw [if_neg hClockCall] at hParent'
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
  rw [if_pos rfl] at hParent'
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
  rw [if_pos hcondB] at hParent'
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

private theorem constFfi_decCall_continuation_of_returned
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
  rw [if_neg hClockCall] at hParent'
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
  rw [if_pos hshapeB] at hParent'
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

private theorem visTreeTauEq {width : Nat} [NeZero width]
    {e : HolEv} {h : PanItreePayload width → HolPtree width}
    {a : HolEv} {g : PanItreePayload width → HolPtree width} {n : Nat}
    (hm : (vis e h : HolPtree width) = (tau^[n]) (vis a g)) : n = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
      rw [Function.iterate_succ_apply'] at hm
      exact absurd hm.symm (holTauNeVis (tau^[m] (vis a g)) e h)

private theorem visTreeEventEq {width : Nat} [NeZero width]
    {e : HolEv} {h : PanItreePayload width → HolPtree width}
    {a : HolEv} {g : PanItreePayload width → HolPtree width} {n : Nat}
    (hm : (vis e h : HolPtree width) = (tau^[n]) (vis a g)) : e = a := by
  have hn := visTreeTauEq hm
  subst hn
  rw [Function.iterate_zero_apply] at hm
  exact (holVisInjEq.mp hm).1

private theorem constFfi_seq_first {width : Nat} {σ : Type} [NeZero width]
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

end Flapjack
