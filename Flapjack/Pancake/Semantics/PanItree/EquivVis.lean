module

public import Flapjack.Pancake.Semantics.PanItree.NondivInr
public import Flapjack.Pancake.Semantics.PanItree.EquivNondiv
public import Flapjack.Pancake.Semantics.PanProps.EvalInvariant
public import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockEq
public import Flapjack.Pancake.Semantics.PanProps.EvaluateMinClock
public import Flapjack.Pancake.Semantics.PanItree.EquivForward
public import Flapjack.Pancake.Semantics.PanItree.EquivMrec

@[expose] public section

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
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
