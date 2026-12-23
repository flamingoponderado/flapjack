module

public import Flapjack.Pancake.Semantics.PanItree.EquivVisNondiv
public import Flapjack.Pancake.Semantics.PanItree.EquivTimeoutLPREFIX
public import Flapjack.Pancake.Semantics.PanItree.EquivNondivImp
public import Flapjack.Pancake.Semantics.PanItree.EquivForwardComplete

@[expose] public section

/-!
# `pan_itreeEquivProof`: bounded evaluation traces agree with the itree trace

HOL `pan_itreeEquivProofScript.sml:2311` `bounded_trace_eq`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.Basis.Pure.MlString
open Flapjack.HolLList
open PanSemStateFiniteExact

private noncomputable abbrev btTree {width : Nat} [NeZero width]
    (p : ProgHOL width) (state : PanBStateFiniteExact width) : HolPtree width :=
  hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p state

private noncomputable abbrev btFs {σ : Type} {width : Nat} [NeZero width]
    (s : PanSemStateFiniteExact width σ) : HolFst σ :=
  (s.ffi.oracle, s.ffi.ffiState)

private def BoundedTraceP {width : Nat} {σ : Type} [NeZero width]
    (ps : ProgHOL width × PanSemStateFiniteExact width σ) : Prop :=
  (∀ k' : Nat,
      (evaluateHOLFiniteState ps.2 ps.1).2.ffi.ioEvents =
        (evaluateHOLFiniteState
          { ps.2 with clock := k' + ps.2.clock } ps.1).2.ffi.ioEvents) →
    holDiv (ps.2.ffi.oracle, ps.2.ffi.ffiState)
        (btTree ps.1 (bstHOL ps.2)) →
      lappendHOL (fromList ps.2.ffi.ioEvents)
          (holTracePrefix (ps.2.ffi.oracle, ps.2.ffi.ffiState)
            (btTree ps.1 (bstHOL ps.2))) =
        fromList (evaluateHOLFiniteState ps.2 ps.1).2.ffi.ioEvents

private theorem decLogEq {width : Nat} {σ : Type} [NeZero width]
    (v : MlS) (sh : ShapeHOL) (e : ExpHOL width) (prog : ProgHOL width)
    (st : PanSemStateFiniteExact width σ) (value : ValueHOL width)
    (hInit : @evalBStateHOLFinite width ‹NeZero width› (bstHOL st)
      (fun a => Classical.propDecidable ((bstHOL st).memaddrs a)) e = some value)
    (hShape : shapeEqHOL sh (shapeOfHOLExact value) = true) :
    (evaluateHOLFiniteState st (.dec v sh e prog)).2.ffi.ioEvents =
      (evaluateHOLFiniteState (setVarHOLFinite v value st) prog).2.ffi.ioEvents := by
  rw [evaluateHOLFiniteState_dec_total]
  dsimp only
  rw [evalExact_bstate_classical st e]
  simp only [hInit, hShape, ite_true]

private theorem iteLogEq {width : Nat} {σ : Type} [NeZero width]
    (guard : ExpHOL width) (c1 c2 : ProgHOL width)
    (st : PanSemStateFiniteExact width σ) (w : BitVec width)
    (hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL st)
      (fun a => Classical.propDecidable ((bstHOL st).memaddrs a)) guard =
      some (.val (.word w))) :
    (evaluateHOLFiniteState st (.ite guard c1 c2)).2.ffi.ioEvents =
      (evaluateHOLFiniteState st (if w ≠ 0 then c1 else c2)).2.ffi.ioEvents := by
  rw [evaluateHOLFiniteState_ite]
  rw [evalExact_bstate_classical st guard]
  simp only [hg]
  by_cases hw : w = 0
  · rw [ite_eq_left hw]
    have hnot : ¬ w ≠ 0 := by
      intro hne
      exact hne hw
    rw [ite_eq_right hnot]
  · rw [ite_eq_right hw]
    rw [ite_eq_left hw]

private theorem btFs_eq_of_eval {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
    (hEval : evaluateHOLFiniteState s p = (res, t))
    (hnt : res ≠ some .timeOut) :
    btFs t = ((btFs s).1, (holCompFfi (btFs s) (btTree p (bstHOL s))).2) := by
  have hSpec := evalForwardSpec_all (width := width) (σ := σ) p s res t hEval hnt
  have hOra := evalOraclePreserved p s res t hEval
  have hComp : holCompFfi (btFs s) (btTree p (bstHOL s)) =
      (ret (.inr (res, bstHOL t)), t.ffi.ffiState) := by
    simpa only [btFs, btTree, evalFst, evalTree] using hSpec.2.1
  rw [btFs, hOra]
  exact Prod.ext rfl (congrArg Prod.snd hComp).symm

private theorem holDiv_head_of_bind_always_ret {width : Nat} {σ : Type} [NeZero width]
    [Nonempty σ] (fs : HolFst σ) (T : HolPtree width)
    (K : PanItreePayload width → HolPtree width)
    (hK : ∀ r, ∃ x, K r = ret x) (h : holDiv fs (holBind T K)) :
    holDiv fs T := by
  rcases (holDiv_bind_cases fs T K).mp h with hT | ⟨n, r, _, hkr⟩
  · exact hT
  · obtain ⟨x, hx⟩ := hK r
    rw [hx] at hkr
    exact ((holDivRet fs x).mp hkr).elim

private theorem evaluateHOLFiniteState_seq_timeout {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (first second : ProgHOL width)
    (t : PanSemStateFiniteExact width σ)
    (h : evaluateHOLFiniteState s first = (some .timeOut, t)) :
    evaluateHOLFiniteState s (.seq first second) = (some .timeOut, t) := by
  rw [evaluateHOLFiniteState_seq_line780]
  simp only [h]

private theorem state_withClock_clock_eq {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) {a b : Nat} (h : a = b) :
    ({ s with clock := a } : PanSemStateFiniteExact width σ) =
      { s with clock := b } := by
  rw [h]

private theorem decClock_setClock {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (k : Nat) (hc : s.clock ≠ 0) :
    ({ s with clock := k + s.clock } : PanSemStateFiniteExact width σ).decClockHOLFinite =
      { s.decClockHOLFinite with clock := k + s.decClockHOLFinite.clock } := by
  dsimp only [decClockHOLFinite]
  rw [show k + s.clock - 1 = k + (s.clock - 1) by omega]

private theorem while_eval_of_body_result {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (guard : ExpHOL width)
    (body : ProgHOL width) (w : BitVec width)
    (hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard =
      some (.val (.word w)))
    (hw : w ≠ 0) (hc : s.clock ≠ 0)
    (resB : Option (PanSemResultExact width)) (tB : PanSemStateFiniteExact width σ)
    (hbody : evaluateHOLFiniteState s.decClockHOLFinite body = (resB, tB))
    (hres : resB = none ∨ resB = some .continue) :
    evaluateHOLFiniteState s (.while guard body) =
      evaluateHOLFiniteState tB (.while guard body) := by
  rw [evaluateHOLFiniteState_while_fixClockRewrite]
  simp only [evalHOLFinite_eq_toExact]
  rw [evalExact_bstate_classical s guard]
  simp only [hg]
  rw [ite_eq_left hw, ite_eq_right hc]
  rw [hbody]
  rcases hres with hres | hres
  · rw [hres]
  · rw [hres]

private theorem while_eval_clock_zero {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (guard : ExpHOL width)
    (body : ProgHOL width) (w : BitVec width)
    (hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard =
      some (.val (.word w)))
    (hw : w ≠ 0) (hc : s.clock = 0) :
    evaluateHOLFiniteState s (.while guard body) =
      (some .timeOut, emptyLocalsHOLFinite s) := by
  rw [evaluateHOLFiniteState_while_fixClockRewrite]
  simp only [evalHOLFinite_eq_toExact]
  rw [evalExact_bstate_classical s guard]
  simp only [hg]
  rw [ite_eq_left hw, ite_eq_left hc]

private theorem while_eval_timeout_result {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (guard : ExpHOL width)
    (body : ProgHOL width) (w : BitVec width)
    (hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard =
      some (.val (.word w)))
    (hw : w ≠ 0) (hc : s.clock ≠ 0)
    (tB : PanSemStateFiniteExact width σ)
    (hbody : evaluateHOLFiniteState s.decClockHOLFinite body =
      (some .timeOut, tB)) :
    evaluateHOLFiniteState s (.while guard body) = (some .timeOut, tB) := by
  rw [evaluateHOLFiniteState_while_fixClockRewrite]
  simp only [evalHOLFinite_eq_toExact]
  rw [evalExact_bstate_classical s guard]
  simp only [hg]
  rw [ite_eq_left hw, ite_eq_right hc]
  rw [hbody]

private theorem evalListHOLFinite_setClock {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (k : Nat)
    (es : List (ExpHOL width)) :
    ({ s with clock := k } : PanSemStateFiniteExact width σ).evalListHOLFinite
        (h := fun a => Classical.propDecidable
          (({ s with clock := k } : PanSemStateFiniteExact width σ).memaddrs a)) es =
      s.evalListHOLFinite
        (h := fun a => Classical.propDecidable (s.memaddrs a)) es := by
  rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact,
    PanSemStateFiniteExact.evalListHOLFinite_eq_toExact]
  rw [evalList_bstate_classical, evalList_bstate_classical]
  have hb : bstHOL ({ s with clock := k } : PanSemStateFiniteExact width σ) =
      bstHOL s := bstHOL_setClock s k
  rw [hb]

private theorem callEntryState_setClock {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (callee : HolFiniteMapExact MlS (ValueHOL width)) (k : Nat)
    (hc : s.clock ≠ 0) :
    callEntryStateHOLFinite { s with clock := k + s.clock } callee =
      { callEntryStateHOLFinite s callee with
        clock := k + (callEntryStateHOLFinite s callee).clock } := by
  dsimp only [callEntryStateHOLFinite]
  rw [show k + s.clock - 1 = k + (s.clock - 1) by omega]

private theorem decCall_eval_clock_zero {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (resultName : MlS) (shape : ShapeHOL) (function : MlS)
    (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
    (values : List (ValueHOL width)) (body : ProgHOL width)
    (callee : HolFiniteMapExact MlS (ValueHOL width)) (returnShape : ShapeHOL)
    (hargs : PanSemStateFiniteExact.evalListHOLFinite state
      (h := fun address => Classical.propDecidable (state.memaddrs address))
      arguments = some values)
    (hlookup : PanSemStateFiniteExact.lookupCodeHOLFinite state.code.lookup
      function values = some (body, callee, returnShape))
    (hclock : state.clock = 0) :
    evaluateHOLFiniteState state
        (.decCall resultName shape function arguments continuation : ProgHOL width) =
      (some .timeOut, emptyLocalsHOLFinite state) := by
  rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
  simp only [hargs, hlookup]
  rw [ite_eq_left hclock]

private theorem decCall_eval_body_timeout {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (resultName : MlS) (shape : ShapeHOL) (function : MlS)
    (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
    (values : List (ValueHOL width)) (body : ProgHOL width)
    (callee : HolFiniteMapExact MlS (ValueHOL width)) (returnShape : ShapeHOL)
    (postState : PanSemStateFiniteExact width σ)
    (hargs : PanSemStateFiniteExact.evalListHOLFinite state
      (h := fun address => Classical.propDecidable (state.memaddrs address))
      arguments = some values)
    (hlookup : PanSemStateFiniteExact.lookupCodeHOLFinite state.code.lookup
      function values = some (body, callee, returnShape))
    (hclock : state.clock ≠ 0)
    (hbody : evaluateHOLFiniteState (callEntryStateHOLFinite state callee) body =
      (some .timeOut, postState)) :
    evaluateHOLFiniteState state
        (.decCall resultName shape function arguments continuation : ProgHOL width) =
      (some .timeOut, emptyLocalsHOLFinite postState) := by
  rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
  simp only [hargs, hlookup]
  rw [ite_eq_right hclock]
  rw [hbody]

private theorem decCall_eval_returned_cont {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (resultName : MlS) (shape : ShapeHOL) (function : MlS)
    (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
    (values : List (ValueHOL width)) (body : ProgHOL width)
    (callee : HolFiniteMapExact MlS (ValueHOL width)) (returnShape : ShapeHOL)
    (value : ValueHOL width) (postState : PanSemStateFiniteExact width σ)
    (hargs : PanSemStateFiniteExact.evalListHOLFinite state
      (h := fun address => Classical.propDecidable (state.memaddrs address))
      arguments = some values)
    (hlookup : PanSemStateFiniteExact.lookupCodeHOLFinite state.code.lookup
      function values = some (body, callee, returnShape))
    (hclock : state.clock ≠ 0)
    (hbody : evaluateHOLFiniteState (callEntryStateHOLFinite state callee) body =
      (some (.returned value), postState))
    (hshape1 : shapeEqHOL (shapeOfHOLExact value) shape = true)
    (hshape2 : shapeEqHOL (shapeOfHOLExact value) returnShape = true) :
    evaluateHOLFiniteState state
        (.decCall resultName shape function arguments continuation : ProgHOL width) =
      (let contState := setVarHOLFinite resultName value
          { postState with locals := state.locals }
       let contOutput := evaluateHOLFiniteState contState continuation
       (contOutput.1,
         { contOutput.2 with
           locals := HolFiniteMapExact.resVarEq contOutput.2.locals
             (resultName, state.locals.lookup resultName) })) := by
  rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
  simp only [hargs, hlookup]
  rw [ite_eq_right hclock]
  rw [hbody]
  simp only [hshape1, hshape2]
  rfl

private theorem notDiv_ret {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (r : PanItreePayload width) :
    ¬ holDiv fs (ret r : HolPtree width) :=
  fun hd => (holDivRet fs r).mp hd

private theorem notDiv_vis_tau_ret {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (e : HolEv)
    (G : PanItreePayload width → HolPtree width)
    (hG : ∀ x, ∃ r, G x = tau (ret r : HolPtree width)) :
    ¬ holDiv fs (vis e G : HolPtree width) := by
  intro hd
  cases hm : fs.1 e.1 fs.2 e.2.1 e.2.2 with
  | ret fs' ws' =>
      by_cases hlen : e.2.2.length = ws'.length
      · obtain ⟨r, hr⟩ := hG (.inl (.inr ws'))
        have hL : holLtree (γ := PanItreePayload width) fs (vis e G) =
            (tau^[2]) (ret r) := by
          rw [holLtreeVis]
          simp only [hm, ite_eq_left hlen]
          rw [hr, holLtreeTau, holLtreeRet]
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        exact hd 2 r hL
      · obtain ⟨r, hr⟩ := hG (.inl (.inl HolFfiOutcome.failed))
        have hL : holLtree (γ := PanItreePayload width) fs (vis e G) =
            (tau^[2]) (ret r) := by
          rw [holLtreeVis]
          simp only [hm, ite_eq_right hlen]
          rw [hr, holLtreeTau, holLtreeRet]
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        exact hd 2 r hL
  | final outcome =>
      obtain ⟨r, hr⟩ := hG (.inl (.inl outcome))
      have hL : holLtree (γ := PanItreePayload width) fs (vis e G) =
          (tau^[2]) (ret r) := by
        rw [holLtreeVis]
        simp only [hm]
        rw [hr, holLtreeTau, holLtreeRet]
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      exact hd 2 r hL

macro "closeHdivContra" h:ident : tactic => `(tactic| (
  first
  | exact (notDiv_ret _ _ $h).elim
  | refine (notDiv_vis_tau_ret (fs := _) (e := _) (G := _) ?_ $h).elim
    intro x
    simp only [holMrec_simps_ret]
    exact ⟨_, rfl⟩))

private def btRel {width : Nat} {σ : Type} [NeZero width]
    (next current : ProgHOL width × PanSemStateFiniteExact width σ) : Prop :=
  Prod.Lex (· < ·) (· < ·) (next.2.clock, sizeOf next.1)
    (current.2.clock, sizeOf current.1)

private theorem btRel_of_clock_le_size_lt {width : Nat} {σ : Type} [NeZero width]
    (p q : ProgHOL width) (sp sq : PanSemStateFiniteExact width σ)
    (hle : sq.clock ≤ sp.clock) (hsize : sizeOf q < sizeOf p) :
    btRel (width := width) (σ := σ) (q, sq) (p, sp) := by
  dsimp only [btRel]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]
    exact Prod.Lex.right _ hsize

private theorem btRel_of_clock_lt {width : Nat} {σ : Type} [NeZero width]
    (p q : ProgHOL width) (sp sq : PanSemStateFiniteExact width σ)
    (hlt : sq.clock < sp.clock) :
    btRel (width := width) (σ := σ) (q, sq) (p, sp) := by
  exact Prod.Lex.left _ _ hlt

private theorem btRel_wf {width : Nat} {σ : Type} [NeZero width] :
    WellFounded (btRel (width := width) (σ := σ)) := by
  have hprod : WellFounded (Prod.Lex Nat.lt Nat.lt) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  exact InvImage.wf
    (fun x : ProgHOL width × PanSemStateFiniteExact width σ =>
      (x.2.clock, sizeOf x.1)) hprod

private theorem boundedTraceAll {width : Nat} {σ : Type} [NeZero width] [Nonempty σ] :
    ∀ (p : ProgHOL width) (s : PanSemStateFiniteExact width σ),
      BoundedTraceP (width := width) (σ := σ) (p, s) := by
  classical
  let motive : ProgHOL width × PanSemStateFiniteExact width σ → Prop :=
    fun pair => BoundedTraceP (width := width) (σ := σ) pair
  have hmain : ∀ pair, motive pair := by
    intro pair
    refine WellFounded.induction (btRel_wf (width := width) (σ := σ)) pair ?_
    intro pair ih
    obtain ⟨p, s⟩ := pair
    cases p with
  | skip =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    have hTree : btTree (.skip : ProgHOL width) (bstHOL s) =
        ret (.inr (none, bstHOL s)) := by
      rw [btTree]
      simp only [hProgMrec, hProg, holMrec_simps_ret]
    rw [hTree] at hdiv
    exact (notDiv_ret _ _ hdiv).elim
  | dec v sh e prog =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    cases hinit : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e with
    | none =>
        have hTree : btTree (.dec v sh e prog) (bstHOL s) =
            ret (.inr (some .error, bstHOL s)) := by
          rw [btTree]
          rw [@holMrecDec width ‹NeZero width› v sh e prog (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hinit]
        rw [hTree] at hdiv
        exact (notDiv_ret (btFs s) _ hdiv).elim
    | some value =>
        cases hs : shapeEqHOL sh (shapeOfHOLExact value) with
        | false =>
            have hTree : btTree (.dec v sh e prog) (bstHOL s) =
                ret (.inr (some .error, bstHOL s)) := by
              rw [btTree]
              rw [@holMrecDec width ‹NeZero width› v sh e prog (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
              simp only [hinit, shapeEqHOL_comm', hs, Bool.false_eq_true,
                ite_false]
            rw [hTree] at hdiv
            exact (notDiv_ret (btFs s) _ hdiv).elim
        | true =>
            let s0 : PanSemStateFiniteExact width σ :=
              setVarHOLFinite v value s
            let K : PanItreePayload width → HolPtree width := fun a =>
              ret (.inr (match a with
                | .inl _ => (some .error, bstHOL s)
                | .inr (result, state') =>
                    (result, { state' with
                      locals := PanSemStateFiniteExact.resVarHOLFinite
                        state'.locals (v, (bstHOL s).locals.lookup v) })))
            have hTreeEq : btTree (.dec v sh e prog) (bstHOL s) =
                tau (holBind (btTree prog (bstHOL s0)) K) := by
              rw [btTree,
                @holMrecDec width ‹NeZero width› v sh e prog (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
              simp only [hinit, shapeEqHOL_comm', hs, ite_true]
              rw [bstHOL_setVar]
              dsimp only [K, btTree]
              rfl
            have hKRet : ∀ r, ∃ x, K r = ret x := by
              intro r
              cases r with
              | inl _ => exact ⟨_, rfl⟩
              | inr p =>
                  rcases p with ⟨result, state'⟩
                  exact ⟨_, rfl⟩
            have hdivBind : holDiv (btFs s)
                (holBind (btTree prog (bstHOL s0)) K) := by
              have := hdiv
              rw [hTreeEq] at this
              exact (holDivTau (btFs s) _).mp this
            have hdivBody : holDiv (btFs s) (btTree prog (bstHOL s0)) := by
              rcases (holDiv_bind_cases (btFs s)
                  (btTree prog (bstHOL s0)) K).mp hdivBind with hhead | htail
              · exact hhead
              · obtain ⟨n, r, hn, hcont⟩ := htail
                obtain ⟨x, hx⟩ := hKRet r
                rw [hx] at hcont
                exact ((holDivRet _ x).mp hcont).elim
            have hTraceTree : holTracePrefix (btFs s)
                (btTree (.dec v sh e prog) (bstHOL s)) =
                holTracePrefix (btFs s) (btTree prog (bstHOL s0)) := by
              rw [hTreeEq, holTracePrefixTau]
              exact holTracePrefixBindDiv (btFs s) (btTree prog (bstHOL s0))
                K hdivBody
            have hInitEx : @evalHOLExact width σ ‹NeZero width› s.toExact
                (fun a => Classical.propDecidable (s.memaddrs a)) e = some value := by
              rw [evalExact_bstate_classical]
              exact hinit
            have hShapeEq : sh = shapeOfHOLExact value :=
              (shapeEqHOL_eq_true sh (shapeOfHOLExact value)).mp hs
            have hsize : sizeOf prog < sizeOf (.dec v sh e prog : ProgHOL width) := by
              simp
            have hPs := btRel_of_clock_le_size_lt (.dec v sh e prog) prog s s0
              (by dsimp only [s0, setVarHOLFinite]
                  exact le_rfl) hsize
            have hP := ih (prog, s0) hPs
            have hkBody : ∀ k' : Nat,
                (evaluateHOLFiniteState s0 prog).2.ffi.ioEvents =
                  (evaluateHOLFiniteState
                    { s0 with clock := k' + s0.clock } prog).2.ffi.ioEvents := by
              intro k'
              let stk : PanSemStateFiniteExact width σ :=
                { s with clock := k' + s.clock }
              have hbst : bstHOL stk = bstHOL s :=
                bstHOL_setClock s (k' + s.clock)
              have hInitK : @evalBStateHOLFinite width ‹NeZero width› (bstHOL stk)
                  (fun a => Classical.propDecidable ((bstHOL stk).memaddrs a))
                  e = some value := by
                rw [hbst]
                exact hinit
              have h1 := decLogEq v sh e prog s value hinit hs
              have h2 := decLogEq v sh e prog stk value hInitK hs
              have hk' := hk k'
              have hset : setVarHOLFinite v value stk =
                  { s0 with clock := k' + s0.clock } := rfl
              rw [hset] at h2
              exact h1.symm.trans (hk'.trans h2)
            have hdivBody' : holDiv (btFs s0) (btTree prog (bstHOL s0)) := by
              simpa only [btFs, s0, setVarHOLFinite] using hdivBody
            have hEq := hP hkBody hdivBody'
            have hLogEq := decLogEq v sh e prog s value hinit hs
            rw [hTraceTree, hLogEq]
            simpa only [btFs, s0, setVarHOLFinite] using hEq
  | assign vk v src =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecAssign (β := HolFfiOutcome ⊕ List (BitVec 8))
      vk v src (bstHOL s)] at hdiv
    repeat (split at hdiv)
    all_goals closeHdivContra hdiv
  | primitive v pop es =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecPrimitive (β := HolFfiOutcome ⊕ List (BitVec 8))
      v pop es (bstHOL s)] at hdiv
    exact (notDiv_ret _ _ hdiv).elim
  | store dst src =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecStore (β := HolFfiOutcome ⊕ List (BitVec 8))
      dst src (bstHOL s)] at hdiv
    exact (notDiv_ret _ _ hdiv).elim
  | store32 dst src =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecStore32 (β := HolFfiOutcome ⊕ List (BitVec 8))
      dst src (bstHOL s)] at hdiv
    exact (notDiv_ret _ _ hdiv).elim
  | storeByte dst src =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecStoreByte (β := HolFfiOutcome ⊕ List (BitVec 8))
      dst src (bstHOL s)] at hdiv
    exact (notDiv_ret _ _ hdiv).elim
  | shMemLoad op vk v ad =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecShMemLoad op vk v ad (bstHOL s)] at hdiv
    repeat (split at hdiv)
    all_goals try split_ifs at hdiv
    all_goals closeHdivContra hdiv
  | shMemStore op ad e =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecShMemStore op ad e (bstHOL s)] at hdiv
    repeat (split at hdiv)
    all_goals try split_ifs at hdiv
    all_goals closeHdivContra hdiv
  | «break» =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, (holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
      (γ := HolFfiOutcome ⊕ List (BitVec 8))
      (δ := HolFfiOutcome ⊕ List (BitVec 8))
      (ε := HolFfiOutcome ⊕ List (BitVec 8))
      (ζ := HolFfiOutcome ⊕ List (BitVec 8))
      (bstHOL s) (MlString.implode []) (MlString.implode [])).2.1] at hdiv
    exact (notDiv_ret _ _ hdiv).elim
  | «continue» =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, (holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
      (γ := HolFfiOutcome ⊕ List (BitVec 8))
      (δ := HolFfiOutcome ⊕ List (BitVec 8))
      (ε := HolFfiOutcome ⊕ List (BitVec 8))
      (ζ := HolFfiOutcome ⊕ List (BitVec 8))
      (bstHOL s) (MlString.implode []) (MlString.implode [])).2.2.2.2] at hdiv
    exact (notDiv_ret _ _ hdiv).elim
  | «return» e =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecReturn (β := HolFfiOutcome ⊕ List (BitVec 8))
      e (bstHOL s)] at hdiv
    repeat (split at hdiv)
    all_goals closeHdivContra hdiv
  | «raise» eid e =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecRaise (β := HolFfiOutcome ⊕ List (BitVec 8))
      eid e (bstHOL s)] at hdiv
    repeat (split at hdiv)
    all_goals closeHdivContra hdiv
  | tick =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, (holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
      (γ := HolFfiOutcome ⊕ List (BitVec 8))
      (δ := HolFfiOutcome ⊕ List (BitVec 8))
      (ε := HolFfiOutcome ⊕ List (BitVec 8))
      (ζ := HolFfiOutcome ⊕ List (BitVec 8))
      (bstHOL s) (MlString.implode []) (MlString.implode [])).2.2.1] at hdiv
    exact (notDiv_ret _ _ hdiv).elim
  | annot v0 v1 =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, (holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
      (γ := HolFfiOutcome ⊕ List (BitVec 8))
      (δ := HolFfiOutcome ⊕ List (BitVec 8))
      (ε := HolFfiOutcome ⊕ List (BitVec 8))
      (ζ := HolFfiOutcome ⊕ List (BitVec 8))
      (bstHOL s) v0 v1).2.2.2.1] at hdiv
    exact (notDiv_ret _ _ hdiv).elim
  | extCall ffi_index ptr1 len1 ptr2 len2 =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    rw [btTree, holMrecExtCall ffi_index ptr1 len1 ptr2 len2
      (bstHOL s)] at hdiv
    repeat (split at hdiv)
    all_goals closeHdivContra hdiv
  | ite guard thenBranch elseBranch =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
    | none =>
        have hTree : btTree (.ite guard thenBranch elseBranch) (bstHOL s) =
            ret (.inr (some .error, bstHOL s)) := by
          rw [btTree, @holMrecIf width ‹NeZero width› guard thenBranch elseBranch
            (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hg]
        rw [hTree] at hdiv
        exact (notDiv_ret (btFs s) _ hdiv).elim
    | some v =>
        cases v with
        | val wv =>
            cases wv with
            | word w =>
                let K : PanItreePayload width → HolPtree width := fun a =>
                  ret (.inr (match a with
                    | .inl _ => (some .error, bstHOL s)
                    | .inr answer => answer))
                let branch : ProgHOL width :=
                  if w ≠ 0 then thenBranch else elseBranch
                have hKRet : ∀ r, ∃ x, K r = ret x := by
                  intro r
                  cases r with
                  | inl _ => exact ⟨_, rfl⟩
                  | inr p =>
                      rcases p with ⟨result, state'⟩
                      exact ⟨_, rfl⟩
                have hTreeEq : btTree (.ite guard thenBranch elseBranch) (bstHOL s) =
                    tau (holBind (btTree branch (bstHOL s)) K) := by
                  rw [btTree, @holMrecIf width ‹NeZero width› guard thenBranch elseBranch
                    (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                  simp only [hg]
                  dsimp only [branch, K]
                  rfl
                have hdivBind : holDiv (btFs s)
                    (holBind (btTree branch (bstHOL s)) K) := by
                  have := hdiv
                  rw [hTreeEq] at this
                  exact (holDivTau (btFs s) _).mp this
                have hdivBranch : holDiv (btFs s) (btTree branch (bstHOL s)) := by
                  rcases (holDiv_bind_cases (btFs s)
                      (btTree branch (bstHOL s)) K).mp hdivBind with hhead | htail
                  · exact hhead
                  · obtain ⟨n, r, hn, hcont⟩ := htail
                    obtain ⟨x, hx⟩ := hKRet r
                    rw [hx] at hcont
                    exact ((holDivRet _ x).mp hcont).elim
                have hTraceTree : holTracePrefix (btFs s)
                    (btTree (.ite guard thenBranch elseBranch) (bstHOL s)) =
                    holTracePrefix (btFs s) (btTree branch (bstHOL s)) := by
                  rw [hTreeEq, holTracePrefixTau]
                  exact holTracePrefixBindDiv (btFs s) (btTree branch (bstHOL s))
                    K hdivBranch
                have hGuardEx : @evalHOLExact width σ ‹NeZero width› s.toExact
                    (fun a => Classical.propDecidable (s.memaddrs a)) guard =
                    some (.val (.word w)) := by
                  rw [evalExact_bstate_classical]
                  exact hg
                have hsizeBranch : sizeOf branch <
                    sizeOf (.ite guard thenBranch elseBranch : ProgHOL width) := by
                  dsimp only [branch]
                  by_cases hw : w ≠ 0
                  · rw [ite_eq_left hw]
                    simp
                    omega
                  · rw [ite_eq_right hw]
                    simp
                have hPb := btRel_of_clock_le_size_lt
                  (.ite guard thenBranch elseBranch) branch s s le_rfl hsizeBranch
                have hP := ih (branch, s) hPb
                have hkBranch : ∀ k' : Nat,
                    (evaluateHOLFiniteState s branch).2.ffi.ioEvents =
                      (evaluateHOLFiniteState
                        { s with clock := k' + s.clock } branch).2.ffi.ioEvents := by
                  intro k'
                  let stk : PanSemStateFiniteExact width σ :=
                    { s with clock := k' + s.clock }
                  have hbst : bstHOL stk = bstHOL s :=
                    bstHOL_setClock s (k' + s.clock)
                  have hgK : @evalBStateHOLFinite width ‹NeZero width› (bstHOL stk)
                      (fun a => Classical.propDecidable ((bstHOL stk).memaddrs a))
                      guard = some (.val (.word w)) := by
                    rw [hbst]
                    exact hg
                  have h1 := iteLogEq guard thenBranch elseBranch s w hg
                  have h2 := iteLogEq guard thenBranch elseBranch stk w hgK
                  have hk' := hk k'
                  have hset : stk = { s with clock := k' + s.clock } := rfl
                  rw [hset] at h2
                  exact h1.symm.trans (hk'.trans h2)
                have hEq := hP hkBranch hdivBranch
                have hLogEq := iteLogEq guard thenBranch elseBranch s w hg
                rw [hTraceTree, hLogEq]
                simpa only [branch, btFs] using hEq
        | rStruct _ =>
            have hTree : btTree (.ite guard thenBranch elseBranch) (bstHOL s) =
                ret (.inr (some .error, bstHOL s)) := by
              rw [btTree, @holMrecIf width ‹NeZero width› guard thenBranch elseBranch
                (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
              simp only [hg]
            rw [hTree] at hdiv
            exact (notDiv_ret (btFs s) _ hdiv).elim
        | nStruct _ _ =>
            have hTree : btTree (.ite guard thenBranch elseBranch) (bstHOL s) =
                ret (.inr (some .error, bstHOL s)) := by
              rw [btTree, @holMrecIf width ‹NeZero width› guard thenBranch elseBranch
                (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
              simp only [hg]
            rw [hTree] at hdiv
            exact (notDiv_ret (btFs s) _ hdiv).elim
  | seq first second =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    let K2 : PanItreePayload width → HolPtree width := fun a' =>
      ret (.inr (match a' with
        | .inl _ => (some .error, bstHOL s)
        | .inr answer => answer))
    let K : PanItreePayload width → HolPtree width := fun a =>
      match a with
      | .inl _ => ret (.inr (some .error, bstHOL s))
      | .inr (result, state') =>
          match result with
          | none => tau (holBind (btTree second state') K2)
          | some result => ret (.inr (some result, state'))
    have hTreeEq : btTree (.seq first second) (bstHOL s) =
        tau (holBind (btTree first (bstHOL s)) K) := by
      rw [btTree, @holMrecSeq width ‹NeZero width› first second (bstHOL s)]
      dsimp only [K, K2, btTree]
      rfl
    have hdivBind : holDiv (btFs s)
        (holBind (btTree first (bstHOL s)) K) := by
      have h := hdiv
      rw [hTreeEq] at h
      exact (holDivTau (btFs s) _).mp h
    have hsizeFirst : sizeOf first <
        sizeOf (.seq first second : ProgHOL width) := by
      simp
      omega
    have hsizeSecond : sizeOf second <
        sizeOf (.seq first second : ProgHOL width) := by
      simp
    rcases (holDiv_bind_cases (btFs s) (btTree first (bstHOL s)) K).mp
        hdivBind with hdivFirst | ⟨n, r, hLr, hdivK⟩
    · have hEvalAll := holDivImpTimeout (btFs s) first s
          ⟨by simpa only [btFs, btTree] using hdivFirst, rfl, rfl⟩
      obtain ⟨t1, hEvalClock⟩ := hEvalAll s.clock
      have hSelf : ({ s with clock := s.clock } :
          PanSemStateFiniteExact width σ) = s := rfl
      have hEval1 : evaluateHOLFiniteState s first = (some .timeOut, t1) := by
        simpa only [hSelf] using hEvalClock
      have hParent1 := evaluateHOLFiniteState_seq_timeout s first second t1 hEval1
      have hkFirst : ∀ k' : Nat,
          (evaluateHOLFiniteState s first).2.ffi.ioEvents =
            (evaluateHOLFiniteState
              { s with clock := k' + s.clock } first).2.ffi.ioEvents := by
        intro k'
        let sk : PanSemStateFiniteExact width σ :=
          { s with clock := k' + s.clock }
        obtain ⟨tk, hEvalK⟩ := hEvalAll (k' + s.clock)
        have hEvalK' : evaluateHOLFiniteState sk first =
            (some .timeOut, tk) := by
          simpa only [sk] using hEvalK
        have hParentK := evaluateHOLFiniteState_seq_timeout sk first second tk hEvalK'
        have hk' := hk k'
        change (evaluateHOLFiniteState s (.seq first second)).2.ffi.ioEvents =
          (evaluateHOLFiniteState sk (.seq first second)).2.ffi.ioEvents at hk'
        rw [hParent1, hParentK] at hk'
        dsimp only at hk'
        have hL : (evaluateHOLFiniteState s first).2.ffi.ioEvents =
            t1.ffi.ioEvents := by
          simp only [hEval1]
        have hR : (evaluateHOLFiniteState
              { s with clock := k' + s.clock } first).2.ffi.ioEvents =
            tk.ffi.ioEvents := by
          simpa only [sk] using congrArg
            (fun x : Option (PanSemResultExact width) ×
                PanSemStateFiniteExact width σ => x.2.ffi.ioEvents) hEvalK'
        rw [hL, hR]
        exact hk'
      have hFrel := btRel_of_clock_le_size_lt (.seq first second) first s s
        le_rfl hsizeFirst
      have hFirst := ih (first, s) hFrel
      have hFirstEq := hFirst hkFirst hdivFirst
      dsimp only at hFirstEq
      rw [hEval1] at hFirstEq
      rw [hTreeEq, holTracePrefixTau,
        holTracePrefixBindDiv (btFs s) (btTree first (bstHOL s)) K hdivFirst,
        hParent1]
      exact hFirstEq
    · obtain ⟨⟨res1, st1⟩, rfl⟩ :=
        holNondivINR (btFs s) first (bstHOL s) n r hLr
      cases res1 with
      | some res1 =>
        have hKret : K (.inr (some res1, st1)) =
            ret (.inr (some res1, st1)) := rfl
        rw [hKret] at hdivK
        exact ((holDivRet _ _).mp hdivK).elim
      | none =>
        have hKred : K (.inr (none, st1)) =
            tau (holBind (btTree second st1) K2) := rfl
        rw [hKred] at hdivK
        have hdivK' : holDiv
            ((btFs s).1,
              (holCompFfi (btFs s) (btTree first (bstHOL s))).2)
            (holBind (btTree second st1) K2) :=
          (holDivTau _ _).mp hdivK
        have hK2Ret : ∀ r, ∃ x, K2 r = ret x := by
          intro r
          cases r with
          | inl _ => exact ⟨_, rfl⟩
          | inr p =>
            rcases p with ⟨res, st⟩
            exact ⟨_, rfl⟩
        have hdivSecAtSt1 : holDiv
            ((btFs s).1,
              (holCompFfi (btFs s) (btTree first (bstHOL s))).2)
            (btTree second st1) :=
          holDiv_head_of_bind_always_ret _ _ K2 hK2Ret hdivK'
        have hKtrace : holTracePrefix
            ((btFs s).1,
              (holCompFfi (btFs s) (btTree first (bstHOL s))).2)
            (K (.inr (none, st1))) =
            holTracePrefix
              ((btFs s).1,
                (holCompFfi (btFs s) (btTree first (bstHOL s))).2)
              (btTree second st1) := by
          rw [hKred, holTracePrefixTau]
          exact holTracePrefixBindDiv _ _ _ hdivSecAtSt1
        cases hEvalFS : evaluateHOLFiniteState s first with
        | mk resS tS =>
          cases resS with
          | none =>
            have hspecT := holNondivEvaluate' (btFs s) first s n
                (none, st1) s.clock none tS
                ⟨hLr, hEvalFS, by simp, rfl, rfl⟩
            have hbstT : bstHOL tS = st1 := hspecT.2.1
            have hFsT := btFs_eq_of_eval first s none tS hEvalFS (by simp)
            have hdivSecT : holDiv (btFs tS)
                (btTree second (bstHOL tS)) := by
              rw [hbstT, hFsT]
              exact hdivSecAtSt1
            have hParentS : evaluateHOLFiniteState s (.seq first second) =
                evaluateHOLFiniteState tS second := by
              rw [evaluateHOLFiniteState_seq_line780, hEvalFS]
            have hkSec : ∀ k' : Nat,
                (evaluateHOLFiniteState tS second).2.ffi.ioEvents =
                  (evaluateHOLFiniteState
                    { tS with clock := k' + tS.clock } second).2.ffi.ioEvents := by
              intro k'
              let sk : PanSemStateFiniteExact width σ :=
                { s with clock := k' + s.clock }
              have hShift := panPropsEvaluateAddClockEq first s none tS k'
                ⟨hEvalFS, by simp⟩
              have hStateL : ({ s with clock := s.clock + k' } :
                  PanSemStateFiniteExact width σ) = sk := by
                dsimp only [sk]
                rw [Nat.add_comm]
              have hStateR : ({ tS with clock := tS.clock + k' } :
                  PanSemStateFiniteExact width σ) =
                  { tS with clock := k' + tS.clock } := by
                rw [Nat.add_comm]
              rw [hStateL, hStateR] at hShift
              have hParentSk : evaluateHOLFiniteState sk (.seq first second) =
                  evaluateHOLFiniteState
                    { tS with clock := k' + tS.clock } second := by
                rw [evaluateHOLFiniteState_seq_line780, hShift]
              have hk' := hk k'
              change (evaluateHOLFiniteState s (.seq first second)).2.ffi.ioEvents =
                (evaluateHOLFiniteState sk (.seq first second)).2.ffi.ioEvents at hk'
              rw [hParentS, hParentSk] at hk'
              exact hk'
            have hleT : tS.clock ≤ s.clock := by
              have h := evaluateHOLFiniteState_clock_le s first
              rw [hEvalFS] at h
              exact h
            have hSrel := btRel_of_clock_le_size_lt (.seq first second) second
              s tS hleT hsizeSecond
            have hSecond := ih (second, tS) hSrel
            have hSecondEq := hSecond hkSec hdivSecT
            have hTraceFirstForward : fromList tS.ffi.ioEvents =
                lappendHOL (fromList s.ffi.ioEvents)
                  (holTracePrefix (btFs s) (btTree first (bstHOL s))) := by
              have h := holEvaluateNondivTraceEq first s none tS
                ⟨hEvalFS, by simp⟩
              simpa only [btFs, btTree] using h
            have hKtraceT : holTracePrefix
                ((btFs s).1,
                  (holCompFfi (btFs s) (btTree first (bstHOL s))).2)
                (K (.inr (none, st1))) =
                holTracePrefix (btFs tS) (btTree second (bstHOL tS)) := by
              rw [hbstT, hFsT]
              exact hKtrace
            have hTraceParent : holTracePrefix (btFs s)
                (btTree (.seq first second) (bstHOL s)) =
                lappendHOL
                  (holTracePrefix (btFs s) (btTree first (bstHOL s)))
                  (holTracePrefix (btFs tS) (btTree second (bstHOL tS))) := by
              rw [hTreeEq, holTracePrefixTau]
              have hApp := holTracePrefixBindAppend (btFs s)
                (btTree first (bstHOL s)) (.inr (none, st1)) K ⟨n, hLr⟩
              rw [hApp, hKtraceT]
            rw [hTraceParent, ← lappendHOL_assoc, ← hTraceFirstForward,
              hSecondEq, hParentS]
          | some rS =>
            by_cases hto : rS = .timeOut
            · rw [hto] at hEvalFS
              obtain ⟨k0, t', hEvalK0, hbstK0, hntK0⟩ :=
                holNondivImpEvaluate' (btFs s) first s n none st1
                  ⟨hLr, rfl, rfl⟩
              obtain ⟨c, hEvalMc⟩ := evalMinClock first { s with clock := k0 }
                none t' ⟨hEvalK0, by simp⟩
              let tC : PanSemStateFiniteExact width σ :=
                { t' with clock := 0 }
              have hEvalSc : evaluateHOLFiniteState
                  { s with clock := c } first = (none, tC) := by
                simpa only [tC] using hEvalMc
              have hcs : s.clock < c := by
                by_contra hnot
                have hcle : c ≤ s.clock := Nat.le_of_not_lt hnot
                have hAdd := panPropsEvaluateAddClockEq first
                  { s with clock := c } none tC (s.clock - c)
                  ⟨hEvalSc, by simp⟩
                have hState : ({ { s with clock := c } with
                    clock := c + (s.clock - c) } :
                    PanSemStateFiniteExact width σ) = s := by
                  rw [show c + (s.clock - c) = s.clock by omega]
                rw [hState, hEvalFS] at hAdd
                exact absurd (Prod.mk.inj hAdd).1 (by simp)
              let Kc := c - s.clock
              have hKc : Kc + s.clock = c := by
                dsimp only [Kc]
                omega
              have hspecT' := holNondivEvaluate' (btFs s) first s n
                  (none, st1) k0 none t'
                  ⟨hLr, hEvalK0, by simp, rfl, rfl⟩
              have hbst_t' : bstHOL t' = st1 := hspecT'.2.1
              have hFs_t' : btFs t' =
                  ((btFs s).1,
                    (holCompFfi (btFs s)
                      (btTree first (bstHOL s))).2) := by
                have h := btFs_eq_of_eval first { s with clock := k0 }
                  none t' hEvalK0 (by simp)
                simpa only [btFs, btTree, bstHOL_setClock] using h
              have hbst_tC : bstHOL tC = st1 := by
                have hb := bstHOL_setClock t' 0
                dsimp only [tC]
                rw [hb, hbst_t']
              have hFs_tC : btFs tC =
                  ((btFs s).1,
                    (holCompFfi (btFs s)
                      (btTree first (bstHOL s))).2) := by
                simpa only [tC, btFs] using hFs_t'
              have hdivSecTC : holDiv (btFs tC)
                  (btTree second (bstHOL tC)) := by
                rw [hbst_tC, hFs_tC]
                exact hdivSecAtSt1
              have hParentS := evaluateHOLFiniteState_seq_timeout s
                first second tS hEvalFS
              have hParentSc : evaluateHOLFiniteState
                  { s with clock := c } (.seq first second) =
                  evaluateHOLFiniteState tC second := by
                rw [evaluateHOLFiniteState_seq_line780, hEvalSc]
              have hStateSK : ({ s with clock := Kc + s.clock } :
                  PanSemStateFiniteExact width σ) =
                  { s with clock := c } := by
                rw [hKc]
              have hkC := hk Kc
              rw [hStateSK, hParentS, hParentSc] at hkC
              have hBaseIO : (evaluateHOLFiniteState tC second).2.ffi.ioEvents =
                  tS.ffi.ioEvents := hkC.symm
              have hkSec : ∀ k'' : Nat,
                  (evaluateHOLFiniteState tC second).2.ffi.ioEvents =
                    (evaluateHOLFiniteState
                      { tC with clock := k'' + tC.clock } second).2.ffi.ioEvents := by
                intro k''
                let tCK : PanSemStateFiniteExact width σ :=
                  { tC with clock := k'' + tC.clock }
                have hShiftK := panPropsEvaluateAddClockEq first
                  { s with clock := c } none tC k''
                  ⟨hEvalSc, by simp⟩
                have hStateIn : ({ { s with clock := c } with
                    clock := c + k'' } :
                    PanSemStateFiniteExact width σ) =
                    { s with clock := c + k'' } := by
                  rfl
                have hStateOut : ({ tC with clock := tC.clock + k'' } :
                    PanSemStateFiniteExact width σ) =
                    { tC with clock := k'' + tC.clock } := by
                  rw [Nat.add_comm]
                rw [hStateIn, hStateOut] at hShiftK
                have hEvalScK : evaluateHOLFiniteState
                    { s with clock := c + k'' } first = (none, tCK) := by
                  simpa only [tCK] using hShiftK
                have hParentScK : evaluateHOLFiniteState
                    { s with clock := c + k'' } (.seq first second) =
                    evaluateHOLFiniteState tCK second := by
                  rw [evaluateHOLFiniteState_seq_line780, hEvalScK]
                have hStateEq2 : ({ s with clock := (Kc + k'') + s.clock } :
                    PanSemStateFiniteExact width σ) =
                    { s with clock := c + k'' } := by
                  have h : (Kc + k'') + s.clock = c + k'' := by omega
                  rw [h]
                have hkK := hk (Kc + k'')
                rw [hStateEq2, hParentS, hParentScK] at hkK
                have hok : (evaluateHOLFiniteState tCK second).2.ffi.ioEvents =
                    tS.ffi.ioEvents := hkK.symm
                have hok' : (evaluateHOLFiniteState
                    { tC with clock := k'' + tC.clock } second).2.ffi.ioEvents =
                    tS.ffi.ioEvents := by
                  simpa only [tCK] using hok
                exact hBaseIO.trans hok'.symm
              have hleTC : tC.clock ≤ s.clock := by
                dsimp only [tC]
                omega
              have hSrelC := btRel_of_clock_le_size_lt (.seq first second) second
                s tC hleTC hsizeSecond
              have hSecond := ih (second, tC) hSrelC
              have hSecondEq := hSecond hkSec hdivSecTC
              have hTraceFirstC : fromList tC.ffi.ioEvents =
                  lappendHOL (fromList s.ffi.ioEvents)
                    (holTracePrefix (btFs s) (btTree first (bstHOL s))) := by
                have h := holEvaluateNondivTraceEq first { s with clock := c }
                  none tC ⟨hEvalSc, by simp⟩
                simpa only [btFs, btTree, bstHOL_setClock] using h
              have hKtraceTC : holTracePrefix
                  ((btFs s).1,
                    (holCompFfi (btFs s) (btTree first (bstHOL s))).2)
                  (K (.inr (none, st1))) =
                  holTracePrefix (btFs tC) (btTree second (bstHOL tC)) := by
                rw [hbst_tC, hFs_tC]
                exact hKtrace
              have hTraceParent : holTracePrefix (btFs s)
                  (btTree (.seq first second) (bstHOL s)) =
                  lappendHOL
                    (holTracePrefix (btFs s) (btTree first (bstHOL s)))
                    (holTracePrefix (btFs tC) (btTree second (bstHOL tC))) := by
                rw [hTreeEq, holTracePrefixTau]
                have hApp := holTracePrefixBindAppend (btFs s)
                  (btTree first (bstHOL s)) (.inr (none, st1)) K ⟨n, hLr⟩
                rw [hApp, hKtraceTC]
              rw [hTraceParent, ← lappendHOL_assoc, ← hTraceFirstC,
                hSecondEq, hParentS]
              rw [hBaseIO]
            · have hnt : (some rS) ≠ some .timeOut := by
                intro h
                exact hto (Option.some.inj h)
              have hspecT := holNondivEvaluate' (btFs s) first s n
                  (none, st1) s.clock (some rS) tS
                  ⟨hLr, hEvalFS, hnt, rfl, rfl⟩
              cases hspecT.1
  | «while» guard body =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    let K : PanItreePayload width → HolPtree width := fun a =>
      match a with
      | .inl _ => ret (.inr (some .error, bstHOL s))
      | .inr (result, state') =>
          match result with
          | none => tau (btTree (.while guard body) state')
          | some .break => ret (.inr (none, state'))
          | some .continue => tau (btTree (.while guard body) state')
          | _ => ret (.inr (result, state'))
    cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
    | none =>
      have hTree : btTree (.while guard body) (bstHOL s) =
          ret (.inr (some .error, bstHOL s)) := by
        rw [btTree, @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
        simp only [hg]
      rw [hTree] at hdiv
      exact (notDiv_ret (btFs s) _ hdiv).elim
    | some v =>
      cases v with
      | rStruct fields =>
        have hTree : btTree (.while guard body) (bstHOL s) =
            ret (.inr (some .error, bstHOL s)) := by
          rw [btTree, @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hg]
        rw [hTree] at hdiv
        exact (notDiv_ret (btFs s) _ hdiv).elim
      | nStruct name fields =>
        have hTree : btTree (.while guard body) (bstHOL s) =
            ret (.inr (some .error, bstHOL s)) := by
          rw [btTree, @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hg]
        rw [hTree] at hdiv
        exact (notDiv_ret (btFs s) _ hdiv).elim
      | val wordLab =>
        cases wordLab with
        | word w =>
          by_cases hw0 : w = 0
          · have hTree : btTree (.while guard body) (bstHOL s) =
                ret (.inr (none, bstHOL s)) := by
              rw [btTree, @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
              simp only [hg]
              rw [ite_eq_left hw0]
            rw [hTree] at hdiv
            exact (notDiv_ret (btFs s) _ hdiv).elim
          · let s0 : PanSemStateFiniteExact width σ := decClockHOLFinite s
            by_cases hclock0 : s.clock = 0
            · have hParentZero := while_eval_clock_zero s guard body w hg hw0 hclock0
              have hEvents : ∀ k : Nat, s.ffi.ioEvents =
                  (evaluateHOLFiniteState
                    { s with clock := k + s.clock } (.while guard body)).2.ffi.ioEvents := by
                intro k
                have hk' := hk k
                have hSelfIO : (evaluateHOLFiniteState s (.while guard body)).2.ffi.ioEvents =
                    s.ffi.ioEvents := by
                  rw [hParentZero]
                  rfl
                rw [hSelfIO] at hk'
                simpa only [hclock0, Nat.add_zero] using hk'
              have hTraceNil := holDivNoTraceLNIL (btFs s) (.while guard body) s
                ⟨by simpa only [btFs, btTree] using hdiv, hEvents, rfl, rfl, hclock0⟩
              rw [hTraceNil, lappendHOL_nil_2nd, hParentZero]
              rfl
            · have hTreeEq : btTree (.while guard body) (bstHOL s) =
                  tau (holBind (btTree body (bstHOL s)) K) := by
                rw [btTree, @holMrecWhile width ‹NeZero width› guard body
                  (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                simp only [hg]
                rw [ite_eq_right hw0]
                dsimp only [K, btTree]
                rfl
              have hdivBind : holDiv (btFs s)
                  (holBind (btTree body (bstHOL s)) K) := by
                have h := hdiv
                rw [hTreeEq] at h
                exact (holDivTau (btFs s) _).mp h
              have hsizeBody : sizeOf body <
                  sizeOf (.while guard body : ProgHOL width) := by
                simp
              rcases (holDiv_bind_cases (btFs s)
                  (btTree body (bstHOL s)) K).mp hdivBind with
                hdivBody | ⟨n, r, hLr, hdivK⟩
              · have hEvalAll := holDivImpTimeout (btFs s0) body s0
                    ⟨by simpa only [btFs, btTree, s0, decClockHOLFinite, bstHOL]
                        using hdivBody,
                      rfl, rfl⟩
                obtain ⟨t1, hEvalClock⟩ := hEvalAll s0.clock
                have hEvalBodyTO : evaluateHOLFiniteState s0 body =
                    (some .timeOut, t1) := by
                  rw [show { s0 with clock := s0.clock } = s0 from rfl] at hEvalClock
                  exact hEvalClock
                have hParentTO := while_eval_timeout_result s guard body w hg
                  hw0 hclock0 t1 hEvalBodyTO
                have hkBody : ∀ k' : Nat,
                    (evaluateHOLFiniteState s0 body).2.ffi.ioEvents =
                      (evaluateHOLFiniteState
                        { s0 with clock := k' + s0.clock } body).2.ffi.ioEvents := by
                  intro k'
                  obtain ⟨tk, hEvalK⟩ := hEvalAll (k' + s0.clock)
                  have hDecSk : ({ s with clock := k' + s.clock } :
                      PanSemStateFiniteExact width σ).decClockHOLFinite =
                      { s0 with clock := k' + s0.clock } := by
                    simpa only [s0] using decClock_setClock s k' hclock0
                  let sk : PanSemStateFiniteExact width σ :=
                    { s with clock := k' + s.clock }
                  have hguardSk : @evalBStateHOLFinite width ‹NeZero width› (bstHOL sk)
                      (fun a => Classical.propDecidable ((bstHOL sk).memaddrs a)) guard =
                      some (.val (.word w)) := by
                    have hbst : bstHOL sk = bstHOL s :=
                      bstHOL_setClock s (k' + s.clock)
                    rw [hbst]
                    exact hg
                  have hclockSk : sk.clock ≠ 0 := by
                    dsimp only [sk]
                    omega
                  have hBodySk : evaluateHOLFiniteState sk.decClockHOLFinite body =
                      (some .timeOut, tk) := by
                    rw [show sk.decClockHOLFinite =
                        { s0 with clock := k' + s0.clock } from hDecSk]
                    simpa only [s0] using hEvalK
                  have hParentSk := while_eval_timeout_result sk guard body w hguardSk
                    hw0 hclockSk tk hBodySk
                  have hk' := hk k'
                  change (evaluateHOLFiniteState s (.while guard body)).2.ffi.ioEvents =
                    (evaluateHOLFiniteState sk (.while guard body)).2.ffi.ioEvents at hk'
                  rw [hParentTO, hParentSk] at hk'
                  have hL : (evaluateHOLFiniteState s0 body).2.ffi.ioEvents =
                      t1.ffi.ioEvents := by
                    simp only [hEvalBodyTO]
                  have hR : (evaluateHOLFiniteState
                        { s0 with clock := k' + s0.clock } body).2.ffi.ioEvents =
                      tk.ffi.ioEvents := by
                    simpa only [s0] using congrArg
                      (fun x : Option (PanSemResultExact width) ×
                          PanSemStateFiniteExact width σ => x.2.ffi.ioEvents) hEvalK
                  rw [hL, hR]
                  exact hk'
                have hdivBodyS0 : holDiv (btFs s0)
                    (btTree body (bstHOL s0)) := by
                  simpa only [btFs, btTree, s0, decClockHOLFinite, bstHOL]
                    using hdivBody
                have hleS0 : s0.clock ≤ s.clock := by
                  dsimp only [s0, decClockHOLFinite]
                  omega
                have hBrel := btRel_of_clock_le_size_lt (.while guard body) body
                  s s0 hleS0 hsizeBody
                have hBody := ih (body, s0) hBrel
                have hBodyEq := hBody hkBody hdivBodyS0
                have hTraceBody : holTracePrefix (btFs s)
                    (btTree (.while guard body) (bstHOL s)) =
                    holTracePrefix (btFs s) (btTree body (bstHOL s)) := by
                  rw [hTreeEq, holTracePrefixTau]
                  exact holTracePrefixBindDiv (btFs s) (btTree body (bstHOL s))
                    K hdivBody
                rw [hTraceBody, hParentTO]
                have hBodyEq' := hBodyEq
                dsimp only at hBodyEq'
                rw [hEvalBodyTO] at hBodyEq'
                simpa only [btFs, btTree, s0, decClockHOLFinite, bstHOL]
                  using hBodyEq'
              · obtain ⟨⟨resB, st1⟩, rfl⟩ :=
                  holNondivINR (btFs s) body (bstHOL s) n r hLr
                by_cases hloopRes : resB = none ∨ resB = some .continue
                · have hKred : K (.inr (resB, st1)) =
                      tau (btTree (.while guard body) st1) := by
                    rcases hloopRes with hresEq | hresEq
                    · rw [hresEq]
                    · rw [hresEq]
                  rw [hKred] at hdivK
                  have hdivLoopSt1 : holDiv
                      ((btFs s).1,
                        (holCompFfi (btFs s) (btTree body (bstHOL s))).2)
                      (btTree (.while guard body) st1) :=
                    (holDivTau _ _).mp hdivK
                  have hKredAt : K (.inr (resB, st1)) =
                      tau (btTree (.while guard body) st1) := hKred
                  have hTraceParentBind : holTracePrefix (btFs s)
                      (btTree (.while guard body) (bstHOL s)) =
                      lappendHOL
                        (holTracePrefix (btFs s) (btTree body (bstHOL s)))
                        (holTracePrefix
                          ((btFs s).1,
                            (holCompFfi (btFs s) (btTree body (bstHOL s))).2)
                          (K (.inr (resB, st1)))) := by
                    rw [hTreeEq, holTracePrefixTau]
                    exact holTracePrefixBindAppend (btFs s)
                      (btTree body (bstHOL s)) (.inr (resB, st1)) K ⟨n, hLr⟩
                  cases hEvalBody : evaluateHOLFiniteState s0 body with
                  | mk resEvalB tB =>
                    by_cases htoB : resEvalB = some .timeOut
                    · have hEvalBodyTO : evaluateHOLFiniteState s0 body =
                          (some .timeOut, tB) := by
                        rw [htoB] at hEvalBody
                        exact hEvalBody
                      have hParentTO := while_eval_timeout_result s guard body w
                        hg hw0 hclock0 tB hEvalBodyTO
                      obtain ⟨k0, t', hEvalK0, hbstK0, hntK0⟩ :=
                        holNondivImpEvaluate' (btFs s) body s n resB st1
                          ⟨hLr, rfl, rfl⟩
                      let c := max k0 s.clock
                      have hleK0 : k0 ≤ c := le_max_left _ _
                      have hleS : s.clock ≤ c := le_max_right _ _
                      have hEvalShift := panPropsEvaluateAddClockEq body
                        { s with clock := k0 } resB t' (c - k0)
                        ⟨hEvalK0, hntK0⟩
                      have hStateIn : ({ { s with clock := k0 } with
                          clock := k0 + (c - k0) } :
                          PanSemStateFiniteExact width σ) =
                          { s with clock := c } := by
                        rw [show k0 + (c - k0) = c from Nat.add_sub_of_le hleK0]
                      rw [hStateIn] at hEvalShift
                      let tC : PanSemStateFiniteExact width σ :=
                        { t' with clock := t'.clock + (c - k0) }
                      have hEvalBodyC : evaluateHOLFiniteState
                          { s with clock := c } body = (resB, tC) := hEvalShift
                      have hbst_tC : bstHOL tC = st1 := by
                        have hb := bstHOL_setClock t' (t'.clock + (c - k0))
                        dsimp only [tC]
                        rw [hb, hbstK0]
                      have hFs_tC : btFs tC =
                          ((btFs s).1,
                            (holCompFfi (btFs s)
                              (btTree body (bstHOL s))).2) := by
                        have h := btFs_eq_of_eval body { s with clock := k0 }
                          resB t' hEvalK0 hntK0
                        have h' : btFs t' =
                            ((btFs s).1,
                              (holCompFfi (btFs s)
                                (btTree body (bstHOL s))).2) := by
                          simpa only [btFs, btTree, bstHOL_setClock] using h
                        simpa only [tC, btFs] using h'
                      have hdivLoopTC : holDiv (btFs tC)
                          (btTree (.while guard body) (bstHOL tC)) := by
                        rw [hbst_tC, hFs_tC]
                        exact hdivLoopSt1
                      have hBodyTOprefix :
                          tB.ffi.ioEvents <+: tC.ffi.ioEvents := by
                        have h := evaluateHOLFiniteState_add_clock_ioEvents_prefix
                          s0 body (c - (s.clock - 1))
                        have hStateEq : ({ s0 with
                            clock := s0.clock + (c - (s.clock - 1)) } :
                            PanSemStateFiniteExact width σ) =
                            { s with clock := c } := by
                          dsimp only [s0, decClockHOLFinite]
                          rw [show s.clock - 1 + (c - (s.clock - 1)) = c by omega]
                        rw [hStateEq, hEvalBodyTO, hEvalBodyC] at h
                        exact h
                      let sk0 : PanSemStateFiniteExact width σ :=
                        { s with clock := c + 1 }
                      have hguardSk0 : @evalBStateHOLFinite width ‹NeZero width›
                          (bstHOL sk0)
                          (fun a => Classical.propDecidable
                            ((bstHOL sk0).memaddrs a)) guard =
                          some (.val (.word w)) := by
                        have hbst : bstHOL sk0 = bstHOL s :=
                          bstHOL_setClock s (c + 1)
                        rw [hbst]
                        exact hg
                      have hclockSk0 : sk0.clock ≠ 0 := by
                        dsimp only [sk0]
                        omega
                      have hBodySk0 : evaluateHOLFiniteState sk0.decClockHOLFinite body =
                          (resB, tC) := by
                        have hDec : sk0.decClockHOLFinite =
                            { s with clock := c } := by
                          dsimp only [sk0, decClockHOLFinite]
                          rw [show c + 1 - 1 = c by omega]
                        rw [hDec]
                        exact hEvalBodyC
                      have hParentSk0 := while_eval_of_body_result sk0 guard body w
                        hguardSk0 hw0 hclockSk0 resB tC hBodySk0 hloopRes
                      let kc0 := (c + 1) - s.clock
                      have hkc0 : kc0 + s.clock = c + 1 := by
                        dsimp only [kc0]
                        omega
                      have hk0' := hk kc0
                      change (evaluateHOLFiniteState s
                          (.while guard body)).2.ffi.ioEvents =
                        (evaluateHOLFiniteState
                          { s with clock := kc0 + s.clock }
                          (.while guard body)).2.ffi.ioEvents at hk0'
                      have hsk0Eq : ({ s with clock := kc0 + s.clock } :
                          PanSemStateFiniteExact width σ) = sk0 := by
                        rw [hkc0]
                      rw [hsk0Eq, hParentTO, hParentSk0] at hk0'
                      have hBaseLoop :
                          (evaluateHOLFiniteState tC
                            (.while guard body)).2.ffi.ioEvents =
                            tB.ffi.ioEvents := hk0'.symm
                      have hkLoop : ∀ extra : Nat,
                          (evaluateHOLFiniteState tC
                            (.while guard body)).2.ffi.ioEvents =
                            (evaluateHOLFiniteState
                              { tC with clock := tC.clock + extra }
                              (.while guard body)).2.ffi.ioEvents := by
                        intro extra
                        let sk : PanSemStateFiniteExact width σ :=
                          { s with clock := c + 1 + extra }
                        have hguardSk : @evalBStateHOLFinite width ‹NeZero width›
                            (bstHOL sk)
                            (fun a => Classical.propDecidable
                              ((bstHOL sk).memaddrs a)) guard =
                            some (.val (.word w)) := by
                          have hbst : bstHOL sk = bstHOL s :=
                            bstHOL_setClock s (c + 1 + extra)
                          rw [hbst]
                          exact hg
                        have hclockSk : sk.clock ≠ 0 := by
                          dsimp only [sk]
                          omega
                        have hAdd := panPropsEvaluateAddClockEq body
                          { s with clock := c } resB tC extra
                          ⟨hEvalBodyC, hntK0⟩
                        have hDec : sk.decClockHOLFinite =
                            { s with clock := c + extra } := by
                          dsimp only [sk, decClockHOLFinite]
                          rw [show c + 1 + extra - 1 = c + extra by omega]
                        have hBodySk : evaluateHOLFiniteState sk.decClockHOLFinite body =
                            (resB, { tC with clock := tC.clock + extra }) := by
                          rw [hDec]
                          simpa only [tC] using hAdd
                        have hParentSk := while_eval_of_body_result sk guard body w
                          hguardSk hw0 hclockSk resB
                          { tC with clock := tC.clock + extra } hBodySk hloopRes
                        let kce := (c + 1 + extra) - s.clock
                        have hkce : kce + s.clock = c + 1 + extra := by
                          dsimp only [kce]
                          omega
                        have hkext := hk kce
                        change (evaluateHOLFiniteState s
                            (.while guard body)).2.ffi.ioEvents =
                          (evaluateHOLFiniteState
                            { s with clock := kce + s.clock }
                            (.while guard body)).2.ffi.ioEvents at hkext
                        have hskeEq : ({ s with clock := kce + s.clock } :
                            PanSemStateFiniteExact width σ) = sk := by
                          rw [hkce]
                        rw [hskeEq, hParentTO, hParentSk] at hkext
                        exact hBaseLoop.trans hkext
                      have hTCioPrefix :
                          tC.ffi.ioEvents <+: tB.ffi.ioEvents := by
                        cases hEvalLoopT : evaluateHOLFiniteState tC
                            (.while guard body) with
                        | mk resF stF =>
                          have hmono := evaluateHOLFiniteState_ioEvents_mono
                            (.while guard body) tC resF stF hEvalLoopT
                          have hio : stF.ffi.ioEvents = tB.ffi.ioEvents := by
                            have := hBaseLoop
                            rw [hEvalLoopT] at this
                            exact this
                          simpa only [hio] using hmono
                      have hTCioEq : tC.ffi.ioEvents = tB.ffi.ioEvents :=
                        hTCioPrefix.eq_of_length_le hBodyTOprefix.length_le
                      let x : PanSemStateFiniteExact width σ :=
                        { tC with clock := 0 }
                      have hEvalAtK : ∀ k : Nat,
                          (evaluateHOLFiniteState { x with clock := k }
                            (.while guard body)).2.ffi.ioEvents =
                            tC.ffi.ioEvents := by
                        intro k
                        by_cases hkle : k ≤ tC.clock
                        · let y : PanSemStateFiniteExact width σ :=
                            { x with clock := k }
                          cases hEvalY : evaluateHOLFiniteState y
                              (.while guard body) with
                          | mk rY sY =>
                            have hpref1 := evaluateHOLFiniteState_ioEvents_mono
                              (.while guard body) y rY sY hEvalY
                            have hpref2 :=
                              evaluateHOLFiniteState_add_clock_ioEvents_prefix
                                y (.while guard body) (tC.clock - k)
                            have hTarget : ({ y with
                                clock := y.clock + (tC.clock - k) } :
                                PanSemStateFiniteExact width σ) = tC := by
                              dsimp only [y, x]
                              rw [show k + (tC.clock - k) = tC.clock by omega]
                            rw [hTarget] at hpref2
                            have hEvT : (evaluateHOLFiniteState tC
                                (.while guard body)).2.ffi.ioEvents =
                                tC.ffi.ioEvents := by
                              rw [hBaseLoop, ← hTCioEq]
                            have hpref1' : tC.ffi.ioEvents <+:
                                (evaluateHOLFiniteState y
                                  (.while guard body)).2.ffi.ioEvents := by
                              have hstart : y.ffi.ioEvents = tC.ffi.ioEvents := rfl
                              simpa only [hEvalY, hstart] using hpref1
                            have hpref2' :
                                (evaluateHOLFiniteState y
                                  (.while guard body)).2.ffi.ioEvents <+:
                                  tC.ffi.ioEvents := by
                              simpa only [hEvT] using hpref2
                            simpa only [hEvalY] using
                              hpref2'.eq_of_length_le hpref1'.length_le
                        · have hkge : tC.clock ≤ k := by omega
                          have hkEq : tC.clock + (k - tC.clock) = k := by omega
                          have hEvalShiftK := hkLoop (k - tC.clock)
                          rw [hkEq] at hEvalShiftK
                          have hStateK : ({ x with clock := k } :
                              PanSemStateFiniteExact width σ) =
                              { tC with clock := k } := by
                            dsimp only [x]
                          rw [hStateK, ← hEvalShiftK, hBaseLoop]
                          exact hTCioEq.symm
                      have hEventsX : ∀ k : Nat, x.ffi.ioEvents =
                          (evaluateHOLFiniteState
                            { x with clock := k + x.clock }
                            (.while guard body)).2.ffi.ioEvents := by
                        intro k
                        have hxclock : x.clock = 0 := rfl
                        have hyState : ({ x with clock := k + x.clock } :
                            PanSemStateFiniteExact width σ) =
                            { x with clock := k } := by
                          rw [hxclock, Nat.add_zero]
                        rw [hyState]
                        have hxio : x.ffi.ioEvents = tC.ffi.ioEvents := rfl
                        rw [hxio]
                        exact (hEvalAtK k).symm
                      have hTraceLoopNil := holDivNoTraceLNIL (btFs x)
                        (.while guard body) x
                        ⟨by simpa only [x, btFs, btTree, bstHOL] using hdivLoopTC,
                          hEventsX, rfl, rfl, rfl⟩
                      have hKtraceNil : holTracePrefix
                          ((btFs s).1,
                            (holCompFfi (btFs s)
                              (btTree body (bstHOL s))).2)
                          (K (.inr (resB, st1))) = lnil := by
                        have hFsx : btFs x =
                            ((btFs s).1,
                              (holCompFfi (btFs s)
                                (btTree body (bstHOL s))).2) := by
                          simpa only [x, btFs] using hFs_tC
                        have hTreeX : bstHOL x = st1 := by
                          have hb : bstHOL x = bstHOL tC := rfl
                          rw [hb, hbst_tC]
                        rw [← hFsx]
                        rw [hKredAt, holTracePrefixTau]
                        rw [← hTreeX]
                        exact hTraceLoopNil
                      have hTraceParent : holTracePrefix (btFs s)
                          (btTree (.while guard body) (bstHOL s)) =
                          holTracePrefix (btFs s)
                            (btTree body (bstHOL s)) := by
                        rw [hTraceParentBind, hKtraceNil, lappendHOL_nil_2nd]
                      have hTraceBodyFwd : fromList tC.ffi.ioEvents =
                          lappendHOL (fromList s.ffi.ioEvents)
                            (holTracePrefix (btFs s)
                              (btTree body (bstHOL s))) := by
                        have h := holEvaluateNondivTraceEq body
                          { s with clock := c } resB tC
                          ⟨hEvalBodyC, hntK0⟩
                        simpa only [btFs, btTree, bstHOL_setClock] using h
                      rw [hTraceParent, hParentTO, ← hTraceBodyFwd, hTCioEq]
                    · have hEvalBody' : evaluateHOLFiniteState
                          { s with clock := s.clock - 1 } body =
                          (resEvalB, tB) := by
                        simpa only [s0, decClockHOLFinite] using hEvalBody
                      have hspecB := holNondivEvaluate' (btFs s) body s n
                          (resB, st1) (s.clock - 1) resEvalB tB
                          ⟨hLr, hEvalBody', htoB, rfl, rfl⟩
                      have hresEvalEq : resEvalB = resB := hspecB.1
                      have hresEval : resEvalB = none ∨ resEvalB = some .continue := by
                        rw [hresEvalEq]
                        exact hloopRes
                      have hbstB : bstHOL tB = st1 := hspecB.2.1
                      have hFsB : btFs tB =
                          ((btFs s).1,
                            (holCompFfi (btFs s)
                              (btTree body (bstHOL s))).2) := by
                        have h := btFs_eq_of_eval body s0 resEvalB tB
                          hEvalBody htoB
                        simpa only [btFs, btTree, s0, decClockHOLFinite, bstHOL] using h
                      have hdivLoopT : holDiv (btFs tB)
                          (btTree (.while guard body) (bstHOL tB)) := by
                        rw [hbstB, hFsB]
                        exact hdivLoopSt1
                      have hParentEval := while_eval_of_body_result s guard body w
                        hg hw0 hclock0 resEvalB tB hEvalBody hresEval
                      have hkLoop : ∀ k' : Nat,
                          (evaluateHOLFiniteState tB
                            (.while guard body)).2.ffi.ioEvents =
                            (evaluateHOLFiniteState
                              { tB with clock := k' + tB.clock }
                              (.while guard body)).2.ffi.ioEvents := by
                        intro k'
                        let sk : PanSemStateFiniteExact width σ :=
                          { s with clock := k' + s.clock }
                        have hguardSk : @evalBStateHOLFinite width ‹NeZero width›
                            (bstHOL sk)
                            (fun a => Classical.propDecidable
                              ((bstHOL sk).memaddrs a)) guard =
                            some (.val (.word w)) := by
                          have hbst : bstHOL sk = bstHOL s :=
                            bstHOL_setClock s (k' + s.clock)
                          rw [hbst]
                          exact hg
                        have hclockSk : sk.clock ≠ 0 := by
                          dsimp only [sk]
                          omega
                        have hAdd := panPropsEvaluateAddClockEq body s0
                          resEvalB tB k' ⟨hEvalBody, htoB⟩
                        have hDecSk : sk.decClockHOLFinite =
                            { s0 with clock := s0.clock + k' } := by
                          dsimp only [sk, s0, decClockHOLFinite]
                          rw [show k' + s.clock - 1 = s.clock - 1 + k' by omega]
                        have hBodySk : evaluateHOLFiniteState sk.decClockHOLFinite
                            body = (resEvalB,
                              { tB with clock := k' + tB.clock }) := by
                          rw [hDecSk]
                          have h' : evaluateHOLFiniteState
                              { s0 with clock := s0.clock + k' } body =
                              (resEvalB, { tB with clock := tB.clock + k' }) := hAdd
                          rw [h']
                          rw [show tB.clock + k' = k' + tB.clock by omega]
                        have hParentSk := while_eval_of_body_result sk guard body w
                          hguardSk hw0 hclockSk resEvalB
                          { tB with clock := k' + tB.clock } hBodySk hresEval
                        have hk' := hk k'
                        change (evaluateHOLFiniteState s
                            (.while guard body)).2.ffi.ioEvents =
                          (evaluateHOLFiniteState sk
                            (.while guard body)).2.ffi.ioEvents at hk'
                        rw [hParentEval, hParentSk] at hk'
                        exact hk'
                      have hclockLt : tB.clock < s.clock := by
                        have hle := evaluateHOLFiniteState_clock_le s0 body
                        rw [hEvalBody] at hle
                        dsimp only [s0, decClockHOLFinite] at hle
                        omega
                      have hLoopRel := btRel_of_clock_lt
                        (.while guard body) (.while guard body) s tB hclockLt
                      have hLoopIH := ih ((.while guard body), tB) hLoopRel
                      have hLoopEq := hLoopIH hkLoop hdivLoopT
                      have hTraceBodyFwd : fromList tB.ffi.ioEvents =
                          lappendHOL (fromList s.ffi.ioEvents)
                            (holTracePrefix (btFs s)
                              (btTree body (bstHOL s))) := by
                        have h := holEvaluateNondivTraceEq body s0 resEvalB tB
                          ⟨hEvalBody, htoB⟩
                        simpa only [btFs, btTree, s0, decClockHOLFinite, bstHOL] using h
                      have hKtraceT : holTracePrefix
                          ((btFs s).1,
                            (holCompFfi (btFs s)
                              (btTree body (bstHOL s))).2)
                          (K (.inr (resB, st1))) =
                          holTracePrefix (btFs tB)
                            (btTree (.while guard body) (bstHOL tB)) := by
                        rw [hbstB, hFsB]
                        rw [hKredAt, holTracePrefixTau]
                      rw [hTraceParentBind, hKtraceT, ← lappendHOL_assoc,
                        ← hTraceBodyFwd, hParentEval]
                      exact hLoopEq
                · have hKret : ∃ z, K (.inr (resB, st1)) = ret z := by
                    cases resB with
                    | none => exact absurd (Or.inl rfl) hloopRes
                    | some rB =>
                      cases rB with
                      | «continue» => exact absurd (Or.inr rfl) hloopRes
                      | _ => exact ⟨_, rfl⟩
                  obtain ⟨z, hz⟩ := hKret
                  rw [hz] at hdivK
                  exact ((holDivRet _ z).mp hdivK).elim
  | call info functionName arguments =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    cases hArgsMap : arguments.mapM (fun e =>
        @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e) with
    | none =>
      have hTree : btTree (.call info functionName arguments) (bstHOL s) =
          ret (.inr (some .error, bstHOL s)) := by
        rw [btTree, @holMrecCall width ‹NeZero width› info functionName arguments
          (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
        simp only [hArgsMap]
      rw [hTree] at hdiv
      exact (notDiv_ret (btFs s) _ hdiv).elim
    | some values =>
      cases hLook : PanSemStateFiniteExact.lookupCodeCanonicalHOL
          (bstHOL s).code functionName values with
      | none =>
        have hTree : btTree (.call info functionName arguments) (bstHOL s) =
            ret (.inr (some .error, bstHOL s)) := by
          rw [btTree, @holMrecCall width ‹NeZero width› info functionName arguments
            (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hArgsMap, hLook]
        rw [hTree] at hdiv
        exact (notDiv_ret (btFs s) _ hdiv).elim
      | some entry =>
        obtain ⟨calleeProgram, newLocals, returnShape⟩ := entry
        have hArgsL : s.evalListHOLFinite
            (h := fun a => Classical.propDecidable (s.memaddrs a))
            arguments = some values := by
          rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact]
          exact (evalList_bstate_classical s arguments).trans hArgsMap
        have hLookL : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup
            functionName values = some (calleeProgram, newLocals, returnShape) := by
          simpa only [lookupCodeCanonicalHOL, bstHOL] using hLook
        let sEntry : PanSemStateFiniteExact width σ :=
          callEntryStateHOLFinite s newLocals
        have hEntryBst : bstHOL sEntry =
            { bstHOL s with locals := newLocals } := by
          simpa only [sEntry] using bstHOL_callEntry s newLocals
        let K : PanItreePayload width → HolPtree width := fun a =>
          holMrec hProgStep (hHandleCallRet info returnShape (bstHOL s) a)
        have hTreeEq : btTree (.call info functionName arguments) (bstHOL s) =
            tau (holBind (btTree calleeProgram (bstHOL sEntry)) K) := by
          rw [btTree, @holMrecCall width ‹NeZero width› info functionName arguments
            (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hArgsMap, hLook]
          rw [← hEntryBst]
        by_cases hclock0 : s.clock = 0
        · have hParentZero := evaluateHOLFiniteState_call_clock_zero s info
            functionName arguments values calleeProgram newLocals returnShape
            hArgsL hLookL hclock0
          have hEvents : ∀ k : Nat, s.ffi.ioEvents =
              (evaluateHOLFiniteState
                { s with clock := k + s.clock }
                (.call info functionName arguments)).2.ffi.ioEvents := by
            intro k
            have hk' := hk k
            have hSelfIO : (evaluateHOLFiniteState s
                (.call info functionName arguments)).2.ffi.ioEvents =
                s.ffi.ioEvents := by
              rw [hParentZero]
              rfl
            rw [hSelfIO] at hk'
            simpa only [hclock0, Nat.add_zero] using hk'
          have hTraceNil := holDivNoTraceLNIL (btFs s)
            (.call info functionName arguments) s
            ⟨by simpa only [btFs, btTree] using hdiv, hEvents, rfl, rfl, hclock0⟩
          rw [hTraceNil, lappendHOL_nil_2nd, hParentZero]
          rfl
        · have hdivBind : holDiv (btFs s)
              (holBind (btTree calleeProgram (bstHOL sEntry)) K) := by
            have h := hdiv
            rw [hTreeEq] at h
            exact (holDivTau (btFs s) _).mp h
          have hEntryClock : sEntry.clock = s.clock - 1 := rfl
          have hEntryClockLt : sEntry.clock < s.clock := by
            rw [hEntryClock]
            omega
          rcases (holDiv_bind_cases (btFs s)
              (btTree calleeProgram (bstHOL sEntry)) K).mp hdivBind with
            hdivCallee | ⟨n, r, hLr, hdivK⟩
          · have hdivCalleeEntry : holDiv (btFs sEntry)
                (btTree calleeProgram (bstHOL sEntry)) := by
              simpa only [btFs, sEntry, callEntryStateHOLFinite] using hdivCallee
            have hEvalAll := holDivImpTimeout (btFs sEntry) calleeProgram sEntry
              ⟨by simpa only [btFs] using hdivCalleeEntry, rfl, rfl⟩
            obtain ⟨tBody, hEvalClock⟩ := hEvalAll sEntry.clock
            have hBodyTO : evaluateHOLFiniteState sEntry calleeProgram =
                (some .timeOut, tBody) := by
              rw [show { sEntry with clock := sEntry.clock } = sEntry from rfl]
                at hEvalClock
              exact hEvalClock
            have hParentTO := evaluateHOLFiniteState_call_body_fallback s info
              functionName arguments values calleeProgram newLocals returnShape
              .timeOut tBody hArgsL hLookL hclock0 hBodyTO
              (Or.inr (Or.inl rfl))
            have hkCallee : ∀ k' : Nat,
                (evaluateHOLFiniteState sEntry calleeProgram).2.ffi.ioEvents =
                  (evaluateHOLFiniteState
                    { sEntry with clock := k' + sEntry.clock }
                    calleeProgram).2.ffi.ioEvents := by
              intro k'
              let sk : PanSemStateFiniteExact width σ :=
                { s with clock := k' + s.clock }
              let sEntryK : PanSemStateFiniteExact width σ :=
                callEntryStateHOLFinite sk newLocals
              have hEntryK : sEntryK =
                  { sEntry with clock := k' + sEntry.clock } := by
                dsimp only [sEntryK, sEntry, sk, callEntryStateHOLFinite]
                rw [show k' + s.clock - 1 = k' + (s.clock - 1) by omega]
              have hArgsMapK : arguments.mapM (fun e =>
                  @evalBStateHOLFinite width ‹NeZero width› (bstHOL sk)
                    (fun a => Classical.propDecidable ((bstHOL sk).memaddrs a)) e) =
                  some values := by
                rw [show bstHOL sk = bstHOL s from
                  bstHOL_setClock s (k' + s.clock)]
                exact hArgsMap
              have hArgsK : sk.evalListHOLFinite
                  (h := fun a => Classical.propDecidable (sk.memaddrs a))
                  arguments = some values := by
                rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact]
                exact (evalList_bstate_classical sk arguments).trans hArgsMapK
              have hLookK : PanSemStateFiniteExact.lookupCodeHOLFinite
                  sk.code.lookup functionName values =
                  some (calleeProgram, newLocals, returnShape) := by
                rw [show sk.code = s.code from rfl]
                exact hLookL
              obtain ⟨tk, hEvalK⟩ := hEvalAll (k' + sEntry.clock)
              have hBodyK : evaluateHOLFiniteState sEntryK calleeProgram =
                  (some .timeOut, tk) := by
                rw [hEntryK]
                exact hEvalK
              have hParentK := evaluateHOLFiniteState_call_body_fallback sk
                info functionName arguments values calleeProgram newLocals
                returnShape .timeOut tk hArgsK hLookK (by
                  dsimp only [sk]
                  omega) hBodyK (Or.inr (Or.inl rfl))
              have hk' := hk k'
              change (evaluateHOLFiniteState s
                  (.call info functionName arguments)).2.ffi.ioEvents =
                (evaluateHOLFiniteState sk
                  (.call info functionName arguments)).2.ffi.ioEvents at hk'
              rw [hParentTO, hParentK] at hk'
              have hL : (evaluateHOLFiniteState sEntry calleeProgram).2.ffi.ioEvents =
                  tBody.ffi.ioEvents := by
                simp only [hBodyTO]
              have hR : (evaluateHOLFiniteState
                    { sEntry with clock := k' + sEntry.clock }
                    calleeProgram).2.ffi.ioEvents =
                  tk.ffi.ioEvents := by
                simpa only using congrArg
                  (fun x : Option (PanSemResultExact width) ×
                      PanSemStateFiniteExact width σ => x.2.ffi.ioEvents) hEvalK
              rw [hL, hR]
              exact hk'
            have hCalleeRel := btRel_of_clock_lt
              (.call info functionName arguments) calleeProgram s sEntry
              hEntryClockLt
            have hCalleeIH := ih (calleeProgram, sEntry) hCalleeRel
            have hCalleeEq := hCalleeIH hkCallee hdivCalleeEntry
            have hTraceBody : holTracePrefix (btFs s)
                (btTree (.call info functionName arguments) (bstHOL s)) =
                holTracePrefix (btFs s)
                  (btTree calleeProgram (bstHOL sEntry)) := by
              rw [hTreeEq, holTracePrefixTau]
              exact holTracePrefixBindDiv (btFs s)
                (btTree calleeProgram (bstHOL sEntry)) K hdivCallee
            rw [hTraceBody, hParentTO]
            have hCalleeEq' := hCalleeEq
            dsimp only at hCalleeEq'
            rw [hBodyTO] at hCalleeEq'
            simpa only [btFs, sEntry, callEntryStateHOLFinite,
              emptyLocalsHOLFinite] using hCalleeEq'
          · obtain ⟨⟨resC, stC⟩, rfl⟩ :=
              holNondivINR (btFs s) calleeProgram (bstHOL sEntry) n r hLr
            let fsAfter := ((btFs s).1,
              (holCompFfi (btFs s)
                (btTree calleeProgram (bstHOL sEntry))).2)
            change holDiv fsAfter (K (.inr (resC, stC))) at hdivK
            dsimp only [K] at hdivK
            cases resC with
            | none =>
              simp only [hHandleCallRet] at hdivK
              try dsimp only at hdivK
              simp only [holMrec_simps_ret] at hdivK
              exact ((holDivRet _ _).mp hdivK).elim
            | some rC =>
              cases rC with
              | error =>
                simp only [hHandleCallRet] at hdivK
                try dsimp only at hdivK
                simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | timeOut =>
                simp only [hHandleCallRet] at hdivK
                try dsimp only at hdivK
                simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | «break» =>
                simp only [hHandleCallRet] at hdivK
                try dsimp only at hdivK
                simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | «continue» =>
                simp only [hHandleCallRet] at hdivK
                try dsimp only at hdivK
                simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | finalFfi event =>
                simp only [hHandleCallRet] at hdivK
                try dsimp only at hdivK
                simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | returned retVal =>
                cases info with
                | none =>
                  simp only [hHandleCallRet] at hdivK
                  try dsimp only at hdivK
                  by_cases hs : shapeEqHOL (shapeOfHOLExact retVal) returnShape = true
                  · rw [ite_eq_left hs] at hdivK
                    try simp only [holMrec_simps_ret] at hdivK
                    exact ((holDivRet _ _).mp hdivK).elim
                  · rw [ite_eq_right hs] at hdivK
                    try simp only [holMrec_simps_ret] at hdivK
                    exact ((holDivRet _ _).mp hdivK).elim
                | some inner =>
                  rcases inner with ⟨returnOpt, handlerOpt⟩
                  cases handlerOpt with
                  | none =>
                    cases returnOpt with
                    | none =>
                      simp only [hHandleCallRet] at hdivK
                      try dsimp only at hdivK
                      by_cases hs : shapeEqHOL (shapeOfHOLExact retVal) returnShape = true
                      · rw [ite_eq_left hs] at hdivK
                        try simp only [holMrec_simps_ret] at hdivK
                        exact ((holDivRet _ _).mp hdivK).elim
                      · rw [ite_eq_right hs] at hdivK
                        try simp only [holMrec_simps_ret] at hdivK
                        exact ((holDivRet _ _).mp hdivK).elim
                    | some returnPair =>
                      rcases returnPair with ⟨kind, name⟩
                      simp only [hHandleCallRet] at hdivK
                      try dsimp only at hdivK
                      by_cases hs : shapeEqHOL (shapeOfHOLExact retVal) returnShape = true
                      · rw [ite_eq_left hs] at hdivK
                        by_cases hv : isValidValueBState (bstHOL s) kind name retVal = true
                        · rw [ite_eq_left hv] at hdivK
                          try simp only [holMrec_simps_ret] at hdivK
                          exact ((holDivRet _ _).mp hdivK).elim
                        · rw [ite_eq_right hv] at hdivK
                          try simp only [holMrec_simps_ret] at hdivK
                          exact ((holDivRet _ _).mp hdivK).elim
                      · rw [ite_eq_right hs] at hdivK
                        try simp only [holMrec_simps_ret] at hdivK
                        exact ((holDivRet _ _).mp hdivK).elim
                  | some handler =>
                    rcases handler with ⟨handlerId, handlerVar, handlerProgram⟩
                    cases returnOpt with
                    | none =>
                      simp only [hHandleCallRet] at hdivK
                      try dsimp only at hdivK
                      by_cases hs : shapeEqHOL (shapeOfHOLExact retVal) returnShape = true
                      · rw [ite_eq_left hs] at hdivK
                        try simp only [holMrec_simps_ret] at hdivK
                        exact ((holDivRet _ _).mp hdivK).elim
                      · rw [ite_eq_right hs] at hdivK
                        try simp only [holMrec_simps_ret] at hdivK
                        exact ((holDivRet _ _).mp hdivK).elim
                    | some returnPair =>
                      rcases returnPair with ⟨kind, name⟩
                      simp only [hHandleCallRet] at hdivK
                      try dsimp only at hdivK
                      by_cases hs : shapeEqHOL (shapeOfHOLExact retVal) returnShape = true
                      · rw [ite_eq_left hs] at hdivK
                        by_cases hv : isValidValueBState (bstHOL s) kind name retVal = true
                        · rw [ite_eq_left hv] at hdivK
                          try simp only [holMrec_simps_ret] at hdivK
                          exact ((holDivRet _ _).mp hdivK).elim
                        · rw [ite_eq_right hv] at hdivK
                          try simp only [holMrec_simps_ret] at hdivK
                          exact ((holDivRet _ _).mp hdivK).elim
                      · rw [ite_eq_right hs] at hdivK
                        try simp only [holMrec_simps_ret] at hdivK
                        exact ((holDivRet _ _).mp hdivK).elim
              | exception eid exn =>
                cases info with
                | none =>
                  simp only [hHandleCallRet] at hdivK
                  try dsimp only at hdivK
                  simp only [holMrec_simps_ret] at hdivK
                  exact ((holDivRet _ _).mp hdivK).elim
                | some inner =>
                  rcases inner with ⟨returnInfo, handlerOpt⟩
                  cases handlerOpt with
                  | none =>
                    simp only [hHandleCallRet] at hdivK
                    try dsimp only at hdivK
                    simp only [holMrec_simps_ret] at hdivK
                    exact ((holDivRet _ _).mp hdivK).elim
                  | some handler =>
                    rcases handler with ⟨handlerId, handlerVar, handlerProgram⟩
                    rw [holMrecHandleCallRetLemma
                      (some (returnInfo, some (handlerId, handlerVar, handlerProgram)))
                      returnShape (bstHOL s)
                      (.inr (some (.exception eid exn), stC))] at hdivK
                    try dsimp only at hdivK
                    by_cases heq : eid = handlerId
                    · subst eid
                      rw [ite_eq_left rfl] at hdivK
                      cases hsl : (bstHOL s).eshapes.lookup handlerId with
                      | none =>
                        simp only [hsl] at hdivK
                        exact ((holDivRet _ _).mp hdivK).elim
                      | some declaredShape =>
                        rw [hsl] at hdivK
                        try dsimp only at hdivK
                        by_cases hcond :
                            (shapeEqHOL (shapeOfHOLExact exn) declaredShape = true ∧
                              isValidValueBState (bstHOL s) .local handlerVar exn = true)
                        · have hc1 := hcond.1
                          have hc2 := hcond.2
                          simp only [hc1, hc2, and_self, ite_true] at hdivK
                          let handlerStateB : PanBStateFiniteExact width :=
                            setVarBState handlerVar exn
                              { stC with locals := (bstHOL s).locals }
                          let KretC : PanItreePayload width → HolPtree width := fun a =>
                            holMrec hProgStep
                              (ret (.inr (match a with
                                | .inl _ => (some .error, stC)
                                | .inr answer' => answer')))
                          have hKretC : ∀ r, ∃ x, KretC r = ret x := by
                            intro r
                            dsimp only [KretC]
                            rw [holMrec_simps_ret]
                            exact ⟨_, rfl⟩
                          have hKrEq : K (.inr (some (.exception handlerId exn), stC)) =
                              tau (holBind (btTree handlerProgram handlerStateB)
                                KretC) := by
                            dsimp only [K, KretC, btTree, handlerStateB]
                            rw [holMrecHandleCallRetLemma
                              (some (returnInfo, some (handlerId, handlerVar,
                                handlerProgram))) returnShape (bstHOL s)
                              (.inr (some (.exception handlerId exn), stC))]
                            dsimp only
                            simp only [hsl, hc1, hc2, and_self, ite_true]
                            rfl
                          have hdivHandlerBind : holDiv fsAfter
                              (holBind (btTree handlerProgram handlerStateB)
                                KretC) := by
                            have h := hdivK
                            change holDiv fsAfter (tau (holBind
                              (btTree handlerProgram handlerStateB) KretC)) at h
                            exact (holDivTau _ _).mp h
                          have hdivHandlerSt : holDiv fsAfter
                              (btTree handlerProgram handlerStateB) :=
                            holDiv_head_of_bind_always_ret fsAfter
                              (btTree handlerProgram handlerStateB)
                              KretC hKretC hdivHandlerBind
                          have hLrEntry : holLtree (γ := PanItreePayload width) (btFs sEntry)
                              (btTree calleeProgram (bstHOL sEntry)) =
                              tau^[n] (ret (.inr (some (.exception handlerId exn),
                                stC))) := by
                            simpa only [btFs, sEntry, callEntryStateHOLFinite]
                              using hLr
                          have hShapePan : s.eshapes.lookup handlerId =
                              some declaredShape := by
                            simpa only [bstHOL] using hsl
                          have hShapeEq : shapeEqHOL (shapeOfHOLExact exn)
                              declaredShape = true := hc1
                          have hValidEq : isValidValueHOLExact s.toExact
                              .local handlerVar exn =
                              isValidValueBState (bstHOL s) .local
                                handlerVar exn := by
                            rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq]
                            exact isValidValueBst s .local handlerVar exn
                          have hValid : isValidValueHOLExact s.toExact
                              .local handlerVar exn = true :=
                            hValidEq.trans hc2
                          cases hEvalBody : evaluateHOLFiniteState sEntry
                              calleeProgram with
                          | mk resEvalB tB =>
                            by_cases htoB : resEvalB = some .timeOut
                            · have hEvalBodyTO : evaluateHOLFiniteState sEntry calleeProgram =
                                  (some .timeOut, tB) := by
                                rw [hEvalBody, htoB]
                              have hParentTO :=
                                evaluateHOLFiniteState_call_body_fallback s
                                  (some (returnInfo,
                                    some (handlerId, handlerVar, handlerProgram)))
                                  functionName arguments values calleeProgram
                                  newLocals returnShape .timeOut tB hArgsL hLookL
                                  hclock0 hEvalBodyTO (Or.inr (Or.inl rfl))
                              obtain ⟨k0, t', hEvalK0, hbstK0, _⟩ :=
                                holNondivImpEvaluate' (btFs sEntry) calleeProgram
                                  sEntry n (some (.exception handlerId exn)) stC
                                  ⟨hLrEntry, rfl, rfl⟩
                              obtain ⟨c, hEvalMc⟩ := evalMinClock calleeProgram
                                { sEntry with clock := k0 }
                                (some (.exception handlerId exn)) t'
                                ⟨hEvalK0, by simp⟩
                              let tC : PanSemStateFiniteExact width σ :=
                                { t' with clock := 0 }
                              have hEvalSc : evaluateHOLFiniteState
                                  { sEntry with clock := c } calleeProgram =
                                  (some (.exception handlerId exn), tC) := by
                                simpa only [tC] using hEvalMc
                              have hcs : sEntry.clock < c := by
                                by_contra hnot
                                have hcle : c ≤ sEntry.clock :=
                                  Nat.le_of_not_lt hnot
                                have hAdd := panPropsEvaluateAddClockEq
                                  calleeProgram { sEntry with clock := c }
                                  (some (.exception handlerId exn)) tC
                                  (sEntry.clock - c) ⟨hEvalSc, by simp⟩
                                have hState : ({ { sEntry with clock := c } with
                                    clock := c + (sEntry.clock - c) } :
                                    PanSemStateFiniteExact width σ) = sEntry := by
                                  rw [show c + (sEntry.clock - c) =
                                    sEntry.clock by omega]
                                rw [hState, hEvalBodyTO] at hAdd
                                exact absurd (Prod.mk.inj hAdd).1 (by simp)
                              have hbst_tC : bstHOL tC = stC := by
                                have hb := bstHOL_setClock t' 0
                                dsimp only [tC]
                                rw [hb, hbstK0]
                              have hFs_tC : btFs tC = fsAfter := by
                                have h := btFs_eq_of_eval calleeProgram
                                  { sEntry with clock := k0 }
                                  (some (.exception handlerId exn)) t' hEvalK0
                                  (by simp)
                                have h' : btFs t' = fsAfter := by
                                  simpa only [btFs, btTree, fsAfter, sEntry,
                                    callEntryStateHOLFinite, bstHOL, bstHOL_setClock]
                                    using h
                                simpa only [tC, btFs] using h'
                              let handlerStateC : PanSemStateFiniteExact width σ :=
                                setVarHOLFinite handlerVar exn
                                  { tC with locals := s.locals }
                              have hHandlerBstC : bstHOL handlerStateC =
                                  handlerStateB := by
                                have hb : bstHOL handlerStateC =
                                    setVarBState handlerVar exn
                                      { bstHOL tC with
                                        locals := (bstHOL s).locals } := by
                                  rw [show handlerStateC = _ from rfl]
                                  rw [bstHOL_setVar, bstHOL_setLocals]
                                  rfl
                                rw [hb, hbst_tC]
                              have hFsHandlerC : btFs handlerStateC = fsAfter := by
                                simpa only [handlerStateC, setVarHOLFinite, btFs]
                                  using hFs_tC
                              have hdivHandlerC : holDiv (btFs handlerStateC)
                                  (btTree handlerProgram (bstHOL handlerStateC)) := by
                                rw [hHandlerBstC, hFsHandlerC]
                                exact hdivHandlerSt
                              have hHandlerSkIO : ∀ extra : Nat,
                                  (evaluateHOLFiniteState
                                    (setVarHOLFinite handlerVar exn
                                      { { tC with clock := extra } with
                                        locals := s.locals })
                                    handlerProgram).2.ffi.ioEvents =
                                    tB.ffi.ioEvents := by
                                intro extra
                                let kp := (c + 1 + extra) - s.clock
                                have hkp : kp + s.clock = c + 1 + extra := by
                                  dsimp only [kp]
                                  omega
                                let sk : PanSemStateFiniteExact width σ :=
                                  { s with clock := kp + s.clock }
                                have hskclock : sk.clock = c + 1 + extra := by
                                  dsimp only [sk]
                                  exact hkp
                                have hAdd := panPropsEvaluateAddClockEq
                                  calleeProgram { sEntry with clock := c }
                                  (some (.exception handlerId exn)) tC extra
                                  ⟨hEvalSc, by simp⟩
                                let tCk : PanSemStateFiniteExact width σ :=
                                  { tC with clock := tC.clock + extra }
                                have hEvalScK : evaluateHOLFiniteState
                                    { sEntry with clock := c + extra }
                                    calleeProgram =
                                    (some (.exception handlerId exn), tCk) := by
                                  simpa only [tCk] using hAdd
                                have hSkEntry : callEntryStateHOLFinite sk newLocals =
                                    { sEntry with clock := c + extra } := by
                                  dsimp only [sk, sEntry, callEntryStateHOLFinite]
                                  rw [show kp + s.clock - 1 = c + extra by omega]
                                have hArgsK : sk.evalListHOLFinite
                                    (h := fun a => Classical.propDecidable
                                      (sk.memaddrs a))
                                    arguments = some values := by
                                  have h := evalListHOLFinite_setClock s
                                    (kp + s.clock) arguments
                                  exact h.trans hArgsL
                                have hLookK : PanSemStateFiniteExact.lookupCodeHOLFinite
                                    sk.code.lookup functionName values =
                                    some (calleeProgram, newLocals, returnShape) := by
                                  rw [show sk.code = s.code from rfl]
                                  exact hLookL
                                have hclockSk : sk.clock ≠ 0 := by
                                  rw [hskclock]
                                  omega
                                have hBodyK : evaluateHOLFiniteState
                                    (callEntryStateHOLFinite sk newLocals)
                                    calleeProgram =
                                    (some (.exception handlerId exn), tCk) := by
                                  rw [hSkEntry]
                                  exact hEvalScK
                                have hShapePanK : sk.eshapes.lookup handlerId =
                                    some declaredShape := by
                                  simpa only [sk] using hShapePan
                                have hValidSk : isValidValueHOLExact sk.toExact
                                    .local handlerVar exn = true := by
                                  have hEq : isValidValueHOLExact sk.toExact
                                      .local handlerVar exn =
                                      isValidValueBState (bstHOL sk) .local
                                        handlerVar exn := by
                                    rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq]
                                    exact isValidValueBst sk .local handlerVar exn
                                  rw [hEq, show bstHOL sk = bstHOL s from
                                    bstHOL_setClock s (kp + s.clock)]
                                  exact hc2
                                have hParentSk :=
                                  evaluateHOLFiniteState_call_matched_exception_handler
                                    sk returnInfo handlerId handlerVar functionName
                                    handlerProgram calleeProgram arguments values
                                    newLocals returnShape exn tCk declaredShape
                                    hArgsK hLookK hclockSk hBodyK hShapePanK
                                    hShapeEq hValidSk
                                have hk' := hk kp
                                change (evaluateHOLFiniteState s
                                    (.call (some (returnInfo,
                                      some (handlerId, handlerVar, handlerProgram)))
                                      functionName arguments)).2.ffi.ioEvents =
                                  (evaluateHOLFiniteState sk
                                    (.call (some (returnInfo,
                                      some (handlerId, handlerVar, handlerProgram)))
                                      functionName arguments)).2.ffi.ioEvents at hk'
                                rw [hParentTO, hParentSk] at hk'
                                have hskLocals : sk.locals = s.locals := rfl
                                have hpostState : tCk = { tC with clock := extra } := by
                                  dsimp only [tCk, tC]
                                  rw [show 0 + extra = extra by omega]
                                have hStateLHS : setVarHOLFinite handlerVar exn
                                      { tCk with locals := sk.locals } =
                                    setVarHOLFinite handlerVar exn
                                      { { tC with clock := extra } with
                                        locals := s.locals } := by
                                  rw [hskLocals, hpostState]
                                rw [hStateLHS] at hk'
                                exact hk'.symm
                              have hkHandlerC : ∀ k'' : Nat,
                                  (evaluateHOLFiniteState handlerStateC
                                    handlerProgram).2.ffi.ioEvents =
                                    (evaluateHOLFiniteState
                                      { handlerStateC with
                                        clock := k'' + handlerStateC.clock }
                                      handlerProgram).2.ffi.ioEvents := by
                                intro k''
                                have hBase : (evaluateHOLFiniteState handlerStateC
                                    handlerProgram).2.ffi.ioEvents =
                                    tB.ffi.ioEvents := by
                                  have h := hHandlerSkIO 0
                                  simpa only [handlerStateC, tC, setVarHOLFinite]
                                    using h
                                have hShift : (evaluateHOLFiniteState
                                    { handlerStateC with
                                      clock := k'' + handlerStateC.clock }
                                    handlerProgram).2.ffi.ioEvents =
                                    tB.ffi.ioEvents := by
                                  have h := hHandlerSkIO k''
                                  have hstate : ({ handlerStateC with
                                      clock := k'' + handlerStateC.clock } :
                                      PanSemStateFiniteExact width σ) =
                                      setVarHOLFinite handlerVar exn
                                        { { tC with clock := k'' } with
                                          locals := s.locals } := by
                                    dsimp only [handlerStateC, tC, setVarHOLFinite]
                                    rw [show k'' + 0 = k'' by omega]
                                  rw [hstate]
                                  exact h
                                exact hBase.trans hShift.symm
                              have hHandlerClock : handlerStateC.clock = 0 := rfl
                              have hHandlerClockLt :
                                  handlerStateC.clock < s.clock := by
                                rw [hHandlerClock]
                                omega
                              have hHandlerRel := btRel_of_clock_lt
                                (.call (some (returnInfo,
                                  some (handlerId, handlerVar, handlerProgram)))
                                  functionName arguments)
                                handlerProgram s handlerStateC hHandlerClockLt
                              have hHandlerIH := ih
                                (handlerProgram, handlerStateC) hHandlerRel
                              have hHandlerEq := hHandlerIH hkHandlerC hdivHandlerC
                              have hTraceCalleeFwdC : fromList tC.ffi.ioEvents =
                                  lappendHOL (fromList s.ffi.ioEvents)
                                    (holTracePrefix (btFs s)
                                      (btTree calleeProgram (bstHOL sEntry))) := by
                                have h := holEvaluateNondivTraceEq calleeProgram
                                  { sEntry with clock := c }
                                  (some (.exception handlerId exn)) tC
                                  ⟨hEvalSc, by simp⟩
                                simpa only [btFs, btTree, sEntry,
                                  callEntryStateHOLFinite, bstHOL, bstHOL_setClock] using h
                              have hKtraceC : holTracePrefix fsAfter
                                  (K (.inr (some (.exception handlerId exn),
                                    stC))) =
                                  holTracePrefix (btFs handlerStateC)
                                    (btTree handlerProgram (bstHOL handlerStateC)) := by
                                rw [hKrEq, holTracePrefixTau,
                                  hFsHandlerC, hHandlerBstC]
                                exact holTracePrefixBindDiv fsAfter
                                  (btTree handlerProgram handlerStateB)
                                  KretC hdivHandlerSt
                              have hTraceParentC : holTracePrefix (btFs s)
                                  (btTree (.call (some (returnInfo,
                                      some (handlerId, handlerVar, handlerProgram)))
                                      functionName arguments) (bstHOL s)) =
                                  lappendHOL
                                    (holTracePrefix (btFs s)
                                      (btTree calleeProgram (bstHOL sEntry)))
                                    (holTracePrefix (btFs handlerStateC)
                                      (btTree handlerProgram
                                        (bstHOL handlerStateC))) := by
                                rw [hTreeEq, holTracePrefixTau]
                                have hApp := holTracePrefixBindAppend (btFs s)
                                  (btTree calleeProgram (bstHOL sEntry))
                                  (.inr (some (.exception handlerId exn), stC))
                                  K ⟨n, hLr⟩
                                rw [hApp]
                                rw [show ((btFs s).1, (holCompFfi (btFs s)
                                    (btTree calleeProgram (bstHOL sEntry))).2) =
                                    fsAfter from rfl]
                                rw [hKtraceC]
                              rw [hTraceParentC, ← lappendHOL_assoc,
                                ← hTraceCalleeFwdC, hParentTO]
                              have hHandlerIO :
                                  (evaluateHOLFiniteState handlerStateC
                                    handlerProgram).2.ffi.ioEvents =
                                    tB.ffi.ioEvents := by
                                have h := hHandlerSkIO 0
                                simpa only [handlerStateC, tC, setVarHOLFinite]
                                  using h
                              have hffiC : handlerStateC.ffi = tC.ffi := rfl
                              simpa only [btFs, hffiC, hHandlerIO, emptyLocalsHOLFinite]
                                using hHandlerEq
                            · have hEvalBody' : evaluateHOLFiniteState
                                  { sEntry with clock := sEntry.clock }
                                  calleeProgram = (resEvalB, tB) := by
                                simpa only using hEvalBody
                              have hspecB := holNondivEvaluate' (btFs sEntry)
                                  calleeProgram sEntry n
                                  (some (.exception handlerId exn), stC)
                                  sEntry.clock resEvalB tB
                                  ⟨hLrEntry, hEvalBody', htoB, rfl, rfl⟩
                              have hresEval : resEvalB =
                                  some (.exception handlerId exn) := hspecB.1
                              have hBodyEx : evaluateHOLFiniteState sEntry
                                  calleeProgram =
                                  (some (.exception handlerId exn), tB) := by
                                rw [hEvalBody, hresEval]
                              have hbstB : bstHOL tB = stC := hspecB.2.1
                              have hFsB : btFs tB = fsAfter := by
                                have h := btFs_eq_of_eval calleeProgram sEntry
                                  resEvalB tB hEvalBody htoB
                                simpa only [btFs, btTree, fsAfter, sEntry,
                                  callEntryStateHOLFinite] using h
                              let handlerState : PanSemStateFiniteExact width σ :=
                                setVarHOLFinite handlerVar exn
                                  { tB with locals := s.locals }
                              have hHandlerBst : bstHOL handlerState =
                                  setVarBState handlerVar exn
                                    { bstHOL tB with
                                      locals := (bstHOL s).locals } := by
                                rw [show handlerState = _ from rfl]
                                rw [bstHOL_setVar, bstHOL_setLocals]
                                rfl
                              have hHandlerBst' : bstHOL handlerState =
                                  handlerStateB := by
                                rw [hHandlerBst, hbstB]
                              have hFsHandler : btFs handlerState = fsAfter := by
                                simpa only [handlerState, setVarHOLFinite, btFs]
                                  using hFsB
                              have hdivHandler : holDiv (btFs handlerState)
                                  (btTree handlerProgram (bstHOL handlerState)) := by
                                rw [hHandlerBst', hFsHandler]
                                exact hdivHandlerSt
                              have hParentHandler :=
                                evaluateHOLFiniteState_call_matched_exception_handler
                                  s returnInfo handlerId handlerVar functionName
                                  handlerProgram calleeProgram arguments values
                                  newLocals returnShape exn tB declaredShape
                                  hArgsL hLookL hclock0 hBodyEx hShapePan
                                  hShapeEq hValid
                              have hkHandler : ∀ k' : Nat,
                                  (evaluateHOLFiniteState handlerState
                                    handlerProgram).2.ffi.ioEvents =
                                    (evaluateHOLFiniteState
                                      { handlerState with
                                        clock := k' + handlerState.clock }
                                      handlerProgram).2.ffi.ioEvents := by
                                intro k'
                                let sk : PanSemStateFiniteExact width σ :=
                                  { s with clock := k' + s.clock }
                                let sEntryK : PanSemStateFiniteExact width σ :=
                                  callEntryStateHOLFinite sk newLocals
                                have hEntryK : sEntryK =
                                    { sEntry with clock := k' + sEntry.clock } := by
                                  simpa only [sEntryK, sEntry, sk] using
                                    callEntryState_setClock s newLocals k' hclock0
                                have hArgsK : sk.evalListHOLFinite
                                    (h := fun a => Classical.propDecidable
                                      (sk.memaddrs a))
                                    arguments = some values := by
                                  have h := evalListHOLFinite_setClock s
                                    (k' + s.clock) arguments
                                  simpa only [sk] using h.trans hArgsL
                                have hLookK : PanSemStateFiniteExact.lookupCodeHOLFinite
                                    sk.code.lookup functionName values =
                                    some (calleeProgram, newLocals, returnShape) := by
                                  rw [show sk.code = s.code from rfl]
                                  exact hLookL
                                have hAddBody := panPropsEvaluateAddClockEq
                                  calleeProgram sEntry resEvalB tB k'
                                  ⟨hEvalBody, htoB⟩
                                let postK : PanSemStateFiniteExact width σ :=
                                  { tB with clock := tB.clock + k' }
                                have hBodyK : evaluateHOLFiniteState sEntryK
                                    calleeProgram =
                                    (some (.exception handlerId exn), postK) := by
                                  rw [hEntryK]
                                  have hStateIn : ({ sEntry with
                                      clock := k' + sEntry.clock } :
                                      PanSemStateFiniteExact width σ) =
                                      { sEntry with clock := sEntry.clock + k' } := by
                                    rw [Nat.add_comm]
                                  rw [hStateIn]
                                  have hAddBody' := hAddBody
                                  rw [hresEval] at hAddBody'
                                  exact hAddBody'
                                have hShapePanK : sk.eshapes.lookup handlerId =
                                    some declaredShape := by
                                  simpa only [sk] using hShapePan
                                have hValidSk : isValidValueHOLExact sk.toExact
                                    .local handlerVar exn = true := by
                                  have hEq : isValidValueHOLExact sk.toExact
                                      .local handlerVar exn =
                                      isValidValueBState (bstHOL sk) .local
                                        handlerVar exn := by
                                    rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq]
                                    exact isValidValueBst sk .local handlerVar exn
                                  rw [hEq, show bstHOL sk = bstHOL s from
                                    bstHOL_setClock s (k' + s.clock)]
                                  exact hc2
                                have hclockSk : sk.clock ≠ 0 := by
                                  dsimp only [sk]
                                  omega
                                let handlerStateK : PanSemStateFiniteExact width σ :=
                                  setVarHOLFinite handlerVar exn
                                    { postK with locals := s.locals }
                                have hParentSk :=
                                  evaluateHOLFiniteState_call_matched_exception_handler
                                    sk returnInfo handlerId handlerVar functionName
                                    handlerProgram calleeProgram arguments values
                                    newLocals returnShape exn postK declaredShape
                                    hArgsK hLookK hclockSk hBodyK hShapePanK
                                    hShapeEq hValidSk
                                have hk' := hk k'
                                change (evaluateHOLFiniteState s
                                    (.call (some (returnInfo,
                                      some (handlerId, handlerVar, handlerProgram)))
                                      functionName arguments)).2.ffi.ioEvents =
                                  (evaluateHOLFiniteState sk
                                    (.call (some (returnInfo,
                                      some (handlerId, handlerVar, handlerProgram)))
                                      functionName arguments)).2.ffi.ioEvents at hk'
                                rw [hParentHandler, hParentSk] at hk'
                                dsimp only [handlerStateK, handlerState, postK, sk,
                                  setVarHOLFinite] at hk' ⊢
                                rw [Nat.add_comm tB.clock k'] at hk'
                                exact hk'
                              have hleT : tB.clock ≤ sEntry.clock := by
                                have h := evaluateHOLFiniteState_clock_le
                                  sEntry calleeProgram
                                rw [hEvalBody] at h
                                exact h
                              have hHandlerClockLt :
                                  handlerState.clock < s.clock := by
                                have hclockH : handlerState.clock = tB.clock := rfl
                                have hEntryClock : sEntry.clock = s.clock - 1 := rfl
                                rw [hclockH]
                                omega
                              have hHandlerRel := btRel_of_clock_lt
                                (.call (some (returnInfo,
                                  some (handlerId, handlerVar, handlerProgram)))
                                  functionName arguments)
                                handlerProgram s handlerState hHandlerClockLt
                              have hHandlerIH := ih
                                (handlerProgram, handlerState) hHandlerRel
                              have hHandlerEq := hHandlerIH hkHandler hdivHandler
                              have hTraceCalleeFwd : fromList tB.ffi.ioEvents =
                                  lappendHOL (fromList s.ffi.ioEvents)
                                    (holTracePrefix (btFs s)
                                      (btTree calleeProgram (bstHOL sEntry))) := by
                                have h := holEvaluateNondivTraceEq calleeProgram
                                  sEntry resEvalB tB ⟨hEvalBody, htoB⟩
                                simpa only [btFs, btTree, sEntry,
                                  callEntryStateHOLFinite] using h
                              have hKtrace : holTracePrefix fsAfter
                                  (K (.inr (some (.exception handlerId exn),
                                    stC))) =
                                  holTracePrefix (btFs handlerState)
                                    (btTree handlerProgram (bstHOL handlerState)) := by
                                rw [hKrEq, holTracePrefixTau,
                                  hFsHandler, hHandlerBst']
                                exact holTracePrefixBindDiv fsAfter
                                  (btTree handlerProgram handlerStateB)
                                  KretC hdivHandlerSt
                              have hTraceParent : holTracePrefix (btFs s)
                                  (btTree (.call (some (returnInfo,
                                      some (handlerId, handlerVar, handlerProgram)))
                                      functionName arguments) (bstHOL s)) =
                                  lappendHOL
                                    (holTracePrefix (btFs s)
                                      (btTree calleeProgram (bstHOL sEntry)))
                                    (holTracePrefix (btFs handlerState)
                                      (btTree handlerProgram (bstHOL handlerState))) := by
                                rw [hTreeEq, holTracePrefixTau]
                                have hApp := holTracePrefixBindAppend (btFs s)
                                  (btTree calleeProgram (bstHOL sEntry))
                                  (.inr (some (.exception handlerId exn), stC))
                                  K ⟨n, hLr⟩
                                rw [hApp]
                                rw [show ((btFs s).1, (holCompFfi (btFs s)
                                    (btTree calleeProgram (bstHOL sEntry))).2) =
                                    fsAfter from rfl]
                                rw [hKtrace]
                              rw [hTraceParent, ← lappendHOL_assoc,
                                ← hTraceCalleeFwd, hParentHandler]
                              have hHandlerEq' := hHandlerEq
                              dsimp only at hHandlerEq'
                              simpa only [handlerState, setVarHOLFinite]
                                using hHandlerEq'
                        · rw [ite_eq_right hcond] at hdivK
                          exact ((holDivRet _ _).mp hdivK).elim
                    · rw [ite_eq_right heq] at hdivK
                      exact ((holDivRet _ _).mp hdivK).elim
  | decCall resultVariable shape functionName arguments continuation =>
    intro hk hdiv
    dsimp only at hk hdiv ⊢
    cases hArgsMap : arguments.mapM (fun e =>
        @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e) with
    | none =>
      have hTree : btTree (.decCall resultVariable shape functionName
          arguments continuation) (bstHOL s) =
          ret (.inr (some .error, bstHOL s)) := by
        rw [btTree, @holMrecDecCall width ‹NeZero width› resultVariable shape
          functionName arguments continuation (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
        simp only [hArgsMap]
      rw [hTree] at hdiv
      exact (notDiv_ret (btFs s) _ hdiv).elim
    | some values =>
      cases hLook : PanSemStateFiniteExact.lookupCodeCanonicalHOL
          (bstHOL s).code functionName values with
      | none =>
        have hTree : btTree (.decCall resultVariable shape functionName
            arguments continuation) (bstHOL s) =
            ret (.inr (some .error, bstHOL s)) := by
          rw [btTree, @holMrecDecCall width ‹NeZero width› resultVariable shape
            functionName arguments continuation (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hArgsMap, hLook]
        rw [hTree] at hdiv
        exact (notDiv_ret (btFs s) _ hdiv).elim
      | some entry =>
        obtain ⟨calleeProgram, newLocals, returnShape⟩ := entry
        have hArgsL : s.evalListHOLFinite
            (h := fun a => Classical.propDecidable (s.memaddrs a))
            arguments = some values := by
          rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact]
          exact (evalList_bstate_classical s arguments).trans hArgsMap
        have hLookL : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup
            functionName values = some (calleeProgram, newLocals, returnShape) := by
          simpa only [lookupCodeCanonicalHOL, bstHOL] using hLook
        let sEntry : PanSemStateFiniteExact width σ :=
          callEntryStateHOLFinite s newLocals
        have hEntryBst : bstHOL sEntry =
            { bstHOL s with locals := newLocals } := by
          simpa only [sEntry] using bstHOL_callEntry s newLocals
        let K : PanItreePayload width → HolPtree width := fun a =>
          holMrec hProgStep
            (hHandleDecCallRet resultVariable shape continuation returnShape
              (bstHOL s) a)
        have hTreeEq : btTree (.decCall resultVariable shape functionName
            arguments continuation) (bstHOL s) =
            tau (holBind (btTree calleeProgram (bstHOL sEntry)) K) := by
          rw [btTree, @holMrecDecCall width ‹NeZero width› resultVariable shape
            functionName arguments continuation (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hArgsMap, hLook]
          rw [← hEntryBst]
        by_cases hclock0 : s.clock = 0
        · have hParentZero := decCall_eval_clock_zero s resultVariable shape
            functionName arguments continuation values calleeProgram newLocals
            returnShape hArgsL hLookL hclock0
          have hEvents : ∀ k : Nat, s.ffi.ioEvents =
              (evaluateHOLFiniteState
                { s with clock := k + s.clock }
                (.decCall resultVariable shape functionName arguments
                  continuation)).2.ffi.ioEvents := by
            intro k
            have hk' := hk k
            have hSelfIO : (evaluateHOLFiniteState s
                (.decCall resultVariable shape functionName arguments
                  continuation)).2.ffi.ioEvents = s.ffi.ioEvents := by
              rw [hParentZero]
              rfl
            rw [hSelfIO] at hk'
            simpa only [hclock0, Nat.add_zero] using hk'
          have hTraceNil := holDivNoTraceLNIL (btFs s)
            (.decCall resultVariable shape functionName arguments continuation) s
            ⟨by simpa only [btFs, btTree] using hdiv, hEvents, rfl, rfl, hclock0⟩
          rw [hTraceNil, lappendHOL_nil_2nd, hParentZero]
          rfl
        · have hdivBind : holDiv (btFs s)
              (holBind (btTree calleeProgram (bstHOL sEntry)) K) := by
            have h := hdiv
            rw [hTreeEq] at h
            exact (holDivTau (btFs s) _).mp h
          have hEntryClock : sEntry.clock = s.clock - 1 := rfl
          have hEntryClockLt : sEntry.clock < s.clock := by
            rw [hEntryClock]
            omega
          rcases (holDiv_bind_cases (btFs s)
              (btTree calleeProgram (bstHOL sEntry)) K).mp hdivBind with
            hdivCallee | ⟨n, r, hLr, hdivK⟩
          · have hdivCalleeEntry : holDiv (btFs sEntry)
                (btTree calleeProgram (bstHOL sEntry)) := by
              simpa only [btFs, sEntry, callEntryStateHOLFinite] using hdivCallee
            have hEvalAll := holDivImpTimeout (btFs sEntry) calleeProgram sEntry
              ⟨by simpa only [btFs] using hdivCalleeEntry, rfl, rfl⟩
            obtain ⟨tBody, hEvalClock⟩ := hEvalAll sEntry.clock
            have hBodyTO : evaluateHOLFiniteState sEntry calleeProgram =
                (some .timeOut, tBody) := by
              rw [show { sEntry with clock := sEntry.clock } = sEntry from rfl]
                at hEvalClock
              exact hEvalClock
            have hParentTO := decCall_eval_body_timeout s resultVariable shape
              functionName arguments continuation values calleeProgram newLocals
              returnShape tBody hArgsL hLookL hclock0 hBodyTO
            have hkCallee : ∀ k' : Nat,
                (evaluateHOLFiniteState sEntry calleeProgram).2.ffi.ioEvents =
                  (evaluateHOLFiniteState
                    { sEntry with clock := k' + sEntry.clock }
                    calleeProgram).2.ffi.ioEvents := by
              intro k'
              let sk : PanSemStateFiniteExact width σ :=
                { s with clock := k' + s.clock }
              let sEntryK : PanSemStateFiniteExact width σ :=
                callEntryStateHOLFinite sk newLocals
              have hEntryK : sEntryK =
                  { sEntry with clock := k' + sEntry.clock } := by
                simpa only [sEntryK, sEntry, sk] using
                  callEntryState_setClock s newLocals k' hclock0
              have hArgsK : sk.evalListHOLFinite
                  (h := fun a => Classical.propDecidable (sk.memaddrs a))
                  arguments = some values := by
                have h := evalListHOLFinite_setClock s
                  (k' + s.clock) arguments
                simpa only [sk] using h.trans hArgsL
              have hLookK : PanSemStateFiniteExact.lookupCodeHOLFinite
                  sk.code.lookup functionName values =
                  some (calleeProgram, newLocals, returnShape) := by
                rw [show sk.code = s.code from rfl]
                exact hLookL
              obtain ⟨tk, hEvalK⟩ := hEvalAll (k' + sEntry.clock)
              have hBodyK : evaluateHOLFiniteState sEntryK calleeProgram =
                  (some .timeOut, tk) := by
                rw [hEntryK]
                exact hEvalK
              have hParentK := decCall_eval_body_timeout sk resultVariable shape
                functionName arguments continuation values calleeProgram newLocals
                returnShape tk hArgsK hLookK (by
                  dsimp only [sk]
                  omega) hBodyK
              have hk' := hk k'
              change (evaluateHOLFiniteState s
                  (.decCall resultVariable shape functionName arguments
                    continuation)).2.ffi.ioEvents =
                (evaluateHOLFiniteState sk
                  (.decCall resultVariable shape functionName arguments
                    continuation)).2.ffi.ioEvents at hk'
              rw [hParentTO, hParentK] at hk'
              have hL : (evaluateHOLFiniteState sEntry calleeProgram).2.ffi.ioEvents =
                  tBody.ffi.ioEvents := by
                simp only [hBodyTO]
              have hR : (evaluateHOLFiniteState
                    { sEntry with clock := k' + sEntry.clock }
                    calleeProgram).2.ffi.ioEvents =
                  tk.ffi.ioEvents := by
                simpa only using congrArg
                  (fun x : Option (PanSemResultExact width) ×
                      PanSemStateFiniteExact width σ => x.2.ffi.ioEvents) hEvalK
              rw [hL, hR]
              exact hk'
            have hCalleeRel := btRel_of_clock_lt
              (.decCall resultVariable shape functionName arguments continuation)
              calleeProgram s sEntry hEntryClockLt
            have hCalleeIH := ih (calleeProgram, sEntry) hCalleeRel
            have hCalleeEq := hCalleeIH hkCallee hdivCalleeEntry
            have hTraceBody : holTracePrefix (btFs s)
                (btTree (.decCall resultVariable shape functionName arguments
                  continuation) (bstHOL s)) =
                holTracePrefix (btFs s)
                  (btTree calleeProgram (bstHOL sEntry)) := by
              rw [hTreeEq, holTracePrefixTau]
              exact holTracePrefixBindDiv (btFs s)
                (btTree calleeProgram (bstHOL sEntry)) K hdivCallee
            rw [hTraceBody, hParentTO]
            have hCalleeEq' := hCalleeEq
            dsimp only at hCalleeEq'
            rw [hBodyTO] at hCalleeEq'
            simpa only [btFs, sEntry, callEntryStateHOLFinite,
              emptyLocalsHOLFinite] using hCalleeEq'
          · obtain ⟨⟨resC, stC⟩, rfl⟩ :=
              holNondivINR (btFs s) calleeProgram (bstHOL sEntry) n r hLr
            let fsAfter := ((btFs s).1,
              (holCompFfi (btFs s)
                (btTree calleeProgram (bstHOL sEntry))).2)
            change holDiv fsAfter (K (.inr (resC, stC))) at hdivK
            dsimp only [K] at hdivK
            cases resC with
            | none =>
              simp only [hHandleDecCallRet] at hdivK
              try dsimp only at hdivK
              try simp only [holMrec_simps_ret] at hdivK
              exact ((holDivRet _ _).mp hdivK).elim
            | some rC =>
              cases rC with
              | error =>
                simp only [hHandleDecCallRet] at hdivK
                try dsimp only at hdivK
                try simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | timeOut =>
                simp only [hHandleDecCallRet] at hdivK
                try dsimp only at hdivK
                try simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | «break» =>
                simp only [hHandleDecCallRet] at hdivK
                try dsimp only at hdivK
                try simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | «continue» =>
                simp only [hHandleDecCallRet] at hdivK
                try dsimp only at hdivK
                try simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | exception eid exn =>
                simp only [hHandleDecCallRet] at hdivK
                try dsimp only at hdivK
                try simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | finalFfi event =>
                simp only [hHandleDecCallRet] at hdivK
                try dsimp only at hdivK
                try simp only [holMrec_simps_ret] at hdivK
                exact ((holDivRet _ _).mp hdivK).elim
              | returned retVal =>
                rw [holMrecHandleDecCallRetLemma resultVariable shape
                  continuation returnShape (bstHOL s)
                  (.inr (some (.returned retVal), stC))] at hdivK
                try dsimp only at hdivK
                by_cases hshape :
                    (shapeEqHOL (shapeOfHOLExact retVal) shape = true ∧
                      shapeEqHOL (shapeOfHOLExact retVal) returnShape = true)
                · have hs1 := hshape.1
                  have hs2 := hshape.2
                  simp only [hs1, hs2, and_self, ite_true] at hdivK
                  let contStateB : PanBStateFiniteExact width :=
                    setVarBState resultVariable retVal
                      { stC with locals := (bstHOL s).locals }
                  let KretC : PanItreePayload width → HolPtree width := fun a =>
                    holMrec hProgStep
                      (ret (.inr (match a with
                        | .inl _ => (some .error, stC)
                        | .inr (res, state'') =>
                            (res, { state'' with
                              locals := PanSemStateFiniteExact.resVarHOLFinite
                                state''.locals
                                (resultVariable,
                                  (bstHOL s).locals.lookup resultVariable) }))))
                  have hKretC : ∀ r, ∃ x, KretC r = ret x := by
                    intro r
                    dsimp only [KretC]
                    rw [holMrec_simps_ret]
                    exact ⟨_, rfl⟩
                  have hKrEq : K (.inr (some (.returned retVal), stC)) =
                      tau (holBind (btTree continuation contStateB) KretC) := by
                    dsimp only [K, KretC, btTree, contStateB]
                    rw [holMrecHandleDecCallRetLemma resultVariable shape
                      continuation returnShape (bstHOL s)
                      (.inr (some (.returned retVal), stC))]
                    dsimp only
                    simp only [hs1, hs2, and_self, ite_true]
                    rfl
                  have hdivContBind : holDiv fsAfter
                      (holBind (btTree continuation contStateB) KretC) := by
                    have h := hdivK
                    change holDiv fsAfter (tau (holBind
                      (btTree continuation contStateB) KretC)) at h
                    exact (holDivTau _ _).mp h
                  have hdivContSt : holDiv fsAfter
                      (btTree continuation contStateB) :=
                    holDiv_head_of_bind_always_ret fsAfter
                      (btTree continuation contStateB) KretC hKretC hdivContBind
                  have hLrEntry : holLtree (γ := PanItreePayload width)
                      (btFs sEntry) (btTree calleeProgram (bstHOL sEntry)) =
                      tau^[n] (ret (.inr (some (.returned retVal), stC))) := by
                    simpa only [btFs, sEntry, callEntryStateHOLFinite] using hLr
                  cases hEvalBody : evaluateHOLFiniteState sEntry calleeProgram with
                  | mk resEvalB tB =>
                    by_cases htoB : resEvalB = some .timeOut
                    · have hEvalBodyTO : evaluateHOLFiniteState sEntry calleeProgram =
                          (some .timeOut, tB) := by
                        rw [hEvalBody, htoB]
                      have hParentTO := decCall_eval_body_timeout s resultVariable
                        shape functionName arguments continuation values calleeProgram
                        newLocals returnShape tB hArgsL hLookL hclock0 hEvalBodyTO
                      obtain ⟨k0, t', hEvalK0, hbstK0, _⟩ :=
                        holNondivImpEvaluate' (btFs sEntry) calleeProgram sEntry n
                          (some (.returned retVal)) stC ⟨hLrEntry, rfl, rfl⟩
                      obtain ⟨c, hEvalMc⟩ := evalMinClock calleeProgram
                        { sEntry with clock := k0 } (some (.returned retVal)) t'
                        ⟨hEvalK0, by simp⟩
                      let tC : PanSemStateFiniteExact width σ :=
                        { t' with clock := 0 }
                      have hEvalSc : evaluateHOLFiniteState
                          { sEntry with clock := c } calleeProgram =
                          (some (.returned retVal), tC) := by
                        simpa only [tC] using hEvalMc
                      have hcs : sEntry.clock < c := by
                        by_contra hnot
                        have hcle : c ≤ sEntry.clock := Nat.le_of_not_lt hnot
                        have hAdd := panPropsEvaluateAddClockEq calleeProgram
                          { sEntry with clock := c } (some (.returned retVal)) tC
                          (sEntry.clock - c) ⟨hEvalSc, by simp⟩
                        have hState : ({ { sEntry with clock := c } with
                            clock := c + (sEntry.clock - c) } :
                            PanSemStateFiniteExact width σ) = sEntry := by
                          rw [show c + (sEntry.clock - c) = sEntry.clock by omega]
                        rw [hState, hEvalBodyTO] at hAdd
                        exact absurd (Prod.mk.inj hAdd).1 (by simp)
                      have hbst_tC : bstHOL tC = stC := by
                        have hb := bstHOL_setClock t' 0
                        dsimp only [tC]
                        rw [hb, hbstK0]
                      have hFs_tC : btFs tC = fsAfter := by
                        have h := btFs_eq_of_eval calleeProgram
                          { sEntry with clock := k0 } (some (.returned retVal)) t'
                          hEvalK0 (by simp)
                        have h' : btFs t' = fsAfter := by
                          simpa only [btFs, btTree, fsAfter, sEntry,
                            callEntryStateHOLFinite, bstHOL, bstHOL_setClock] using h
                        simpa only [tC, btFs] using h'
                      let contStateC : PanSemStateFiniteExact width σ :=
                        setVarHOLFinite resultVariable retVal
                          { tC with locals := s.locals }
                      have hContBstC : bstHOL contStateC = contStateB := by
                        have hb : bstHOL contStateC =
                            setVarBState resultVariable retVal
                              { bstHOL tC with locals := (bstHOL s).locals } := by
                          rw [show contStateC = _ from rfl]
                          rw [bstHOL_setVar, bstHOL_setLocals]
                          rfl
                        rw [hb, hbst_tC]
                      have hFsContC : btFs contStateC = fsAfter := by
                        simpa only [contStateC, setVarHOLFinite, btFs]
                          using hFs_tC
                      have hdivContC : holDiv (btFs contStateC)
                          (btTree continuation (bstHOL contStateC)) := by
                        rw [hContBstC, hFsContC]
                        exact hdivContSt
                      have hContSkIO : ∀ extra : Nat,
                          (evaluateHOLFiniteState
                            (setVarHOLFinite resultVariable retVal
                              { { tC with clock := extra } with
                                locals := s.locals })
                            continuation).2.ffi.ioEvents =
                            tB.ffi.ioEvents := by
                        intro extra
                        let kp := (c + 1 + extra) - s.clock
                        have hkp : kp + s.clock = c + 1 + extra := by
                          dsimp only [kp]
                          omega
                        let sk : PanSemStateFiniteExact width σ :=
                          { s with clock := kp + s.clock }
                        have hskclock : sk.clock = c + 1 + extra := by
                          dsimp only [sk]
                          exact hkp
                        have hAdd := panPropsEvaluateAddClockEq calleeProgram
                          { sEntry with clock := c } (some (.returned retVal)) tC
                          extra ⟨hEvalSc, by simp⟩
                        let tCk : PanSemStateFiniteExact width σ :=
                          { tC with clock := tC.clock + extra }
                        have hEvalScK : evaluateHOLFiniteState
                            { sEntry with clock := c + extra } calleeProgram =
                            (some (.returned retVal), tCk) := by
                          simpa only [tCk] using hAdd
                        have hSkEntry : callEntryStateHOLFinite sk newLocals =
                            { sEntry with clock := c + extra } := by
                          dsimp only [sk, sEntry, callEntryStateHOLFinite]
                          rw [show kp + s.clock - 1 = c + extra by omega]
                        have hArgsK : sk.evalListHOLFinite
                            (h := fun a => Classical.propDecidable
                              (sk.memaddrs a))
                            arguments = some values := by
                          have h := evalListHOLFinite_setClock s
                            (kp + s.clock) arguments
                          exact h.trans hArgsL
                        have hLookK : PanSemStateFiniteExact.lookupCodeHOLFinite
                            sk.code.lookup functionName values =
                            some (calleeProgram, newLocals, returnShape) := by
                          rw [show sk.code = s.code from rfl]
                          exact hLookL
                        have hclockSk : sk.clock ≠ 0 := by
                          rw [hskclock]
                          omega
                        have hBodyK : evaluateHOLFiniteState
                            (callEntryStateHOLFinite sk newLocals) calleeProgram =
                            (some (.returned retVal), tCk) := by
                          rw [hSkEntry]
                          exact hEvalScK
                        have hParentSk := decCall_eval_returned_cont sk
                          resultVariable shape functionName arguments continuation
                          values calleeProgram newLocals returnShape retVal tCk
                          hArgsK hLookK hclockSk hBodyK hs1 hs2
                        have hk' := hk kp
                        change (evaluateHOLFiniteState s
                            (.decCall resultVariable shape functionName arguments
                              continuation)).2.ffi.ioEvents =
                          (evaluateHOLFiniteState sk
                            (.decCall resultVariable shape functionName arguments
                              continuation)).2.ffi.ioEvents at hk'
                        rw [hParentTO, hParentSk] at hk'
                        dsimp only at hk'
                        have hskLocals : sk.locals = s.locals := rfl
                        have hpostState : tCk = { tC with clock := extra } := by
                          dsimp only [tCk, tC]
                          rw [show 0 + extra = extra by omega]
                        have hStateLHS : setVarHOLFinite resultVariable retVal
                              { tCk with locals := sk.locals } =
                            setVarHOLFinite resultVariable retVal
                              { { tC with clock := extra } with
                                locals := s.locals } := by
                          rw [hskLocals, hpostState]
                        rw [hStateLHS] at hk'
                        exact hk'.symm
                      have hkContinuationC : ∀ k'' : Nat,
                          (evaluateHOLFiniteState contStateC
                            continuation).2.ffi.ioEvents =
                            (evaluateHOLFiniteState
                              { contStateC with
                                clock := k'' + contStateC.clock }
                              continuation).2.ffi.ioEvents := by
                        intro k''
                        have hBase : (evaluateHOLFiniteState contStateC
                            continuation).2.ffi.ioEvents =
                            tB.ffi.ioEvents := by
                          have h := hContSkIO 0
                          simpa only [contStateC, tC, setVarHOLFinite] using h
                        have hShift : (evaluateHOLFiniteState
                            { contStateC with
                              clock := k'' + contStateC.clock }
                            continuation).2.ffi.ioEvents =
                            tB.ffi.ioEvents := by
                          have h := hContSkIO k''
                          have hstate : ({ contStateC with
                              clock := k'' + contStateC.clock } :
                              PanSemStateFiniteExact width σ) =
                              setVarHOLFinite resultVariable retVal
                                { { tC with clock := k'' } with
                                  locals := s.locals } := by
                            dsimp only [contStateC, tC, setVarHOLFinite]
                            rw [show k'' + 0 = k'' by omega]
                          rw [hstate]
                          exact h
                        exact hBase.trans hShift.symm
                      have hContClock : contStateC.clock = 0 := rfl
                      have hContClockLt : contStateC.clock < s.clock := by
                        rw [hContClock]
                        omega
                      have hContRel := btRel_of_clock_lt
                        (.decCall resultVariable shape functionName arguments
                          continuation)
                        continuation s contStateC hContClockLt
                      have hContIH := ih
                        (continuation, contStateC) hContRel
                      have hContEq := hContIH hkContinuationC hdivContC
                      have hTraceCalleeFwdC : fromList tC.ffi.ioEvents =
                          lappendHOL (fromList s.ffi.ioEvents)
                            (holTracePrefix (btFs s)
                              (btTree calleeProgram (bstHOL sEntry))) := by
                        have h := holEvaluateNondivTraceEq calleeProgram
                          { sEntry with clock := c } (some (.returned retVal))
                          tC ⟨hEvalSc, by simp⟩
                        simpa only [btFs, btTree, sEntry,
                          callEntryStateHOLFinite, bstHOL, bstHOL_setClock]
                          using h
                      have hKtraceC : holTracePrefix fsAfter
                          (K (.inr (some (.returned retVal), stC))) =
                          holTracePrefix (btFs contStateC)
                            (btTree continuation (bstHOL contStateC)) := by
                        rw [hKrEq, holTracePrefixTau, hFsContC, hContBstC]
                        exact holTracePrefixBindDiv fsAfter
                          (btTree continuation contStateB) KretC hdivContSt
                      have hTraceParentC : holTracePrefix (btFs s)
                          (btTree (.decCall resultVariable shape functionName
                            arguments continuation) (bstHOL s)) =
                          lappendHOL
                            (holTracePrefix (btFs s)
                              (btTree calleeProgram (bstHOL sEntry)))
                            (holTracePrefix (btFs contStateC)
                              (btTree continuation (bstHOL contStateC))) := by
                        rw [hTreeEq, holTracePrefixTau]
                        have hApp := holTracePrefixBindAppend (btFs s)
                          (btTree calleeProgram (bstHOL sEntry))
                          (.inr (some (.returned retVal), stC)) K ⟨n, hLr⟩
                        rw [hApp]
                        rw [show ((btFs s).1, (holCompFfi (btFs s)
                            (btTree calleeProgram (bstHOL sEntry))).2) =
                            fsAfter from rfl]
                        rw [hKtraceC]
                      rw [hTraceParentC, ← lappendHOL_assoc,
                        ← hTraceCalleeFwdC, hParentTO]
                      have hContIO :
                          (evaluateHOLFiniteState contStateC
                            continuation).2.ffi.ioEvents =
                            tB.ffi.ioEvents := by
                        have h := hContSkIO 0
                        simpa only [contStateC, tC, setVarHOLFinite] using h
                      have hContEq' := hContEq
                      dsimp only at hContEq'
                      have hffiC : contStateC.ffi = tC.ffi := rfl
                      simpa only [hContIO, hffiC, btFs, emptyLocalsHOLFinite]
                        using hContEq'
                    · have hEvalBody' : evaluateHOLFiniteState
                          { sEntry with clock := sEntry.clock } calleeProgram =
                          (resEvalB, tB) := by
                        simpa only using hEvalBody
                      have hspecB := holNondivEvaluate' (btFs sEntry)
                          calleeProgram sEntry n
                          (some (.returned retVal), stC) sEntry.clock
                          resEvalB tB ⟨hLrEntry, hEvalBody', htoB, rfl, rfl⟩
                      have hresEval : resEvalB = some (.returned retVal) :=
                        hspecB.1
                      have hBodyRet : evaluateHOLFiniteState sEntry
                          calleeProgram = (some (.returned retVal), tB) := by
                        rw [hEvalBody, hresEval]
                      have hbstB : bstHOL tB = stC := hspecB.2.1
                      have hFsB : btFs tB = fsAfter := by
                        have h := btFs_eq_of_eval calleeProgram sEntry resEvalB tB
                          hEvalBody htoB
                        simpa only [btFs, btTree, fsAfter, sEntry,
                          callEntryStateHOLFinite] using h
                      let contState : PanSemStateFiniteExact width σ :=
                        setVarHOLFinite resultVariable retVal
                          { tB with locals := s.locals }
                      have hContBst : bstHOL contState =
                          contStateB := by
                        have hb : bstHOL contState =
                            setVarBState resultVariable retVal
                              { bstHOL tB with
                                locals := (bstHOL s).locals } := by
                          rw [show contState = _ from rfl]
                          rw [bstHOL_setVar, bstHOL_setLocals]
                          rfl
                        rw [hb, hbstB]
                      have hFsCont : btFs contState = fsAfter := by
                        simpa only [contState, setVarHOLFinite, btFs]
                          using hFsB
                      have hdivCont : holDiv (btFs contState)
                          (btTree continuation (bstHOL contState)) := by
                        rw [hContBst, hFsCont]
                        exact hdivContSt
                      have hParentCont := decCall_eval_returned_cont s
                        resultVariable shape functionName arguments continuation
                        values calleeProgram newLocals returnShape retVal tB
                        hArgsL hLookL hclock0 hBodyRet hs1 hs2
                      have hkContinuation : ∀ k' : Nat,
                          (evaluateHOLFiniteState contState
                            continuation).2.ffi.ioEvents =
                            (evaluateHOLFiniteState
                              { contState with clock := k' + contState.clock }
                              continuation).2.ffi.ioEvents := by
                        intro k'
                        let sk : PanSemStateFiniteExact width σ :=
                          { s with clock := k' + s.clock }
                        let sEntryK : PanSemStateFiniteExact width σ :=
                          callEntryStateHOLFinite sk newLocals
                        have hEntryK : sEntryK =
                            { sEntry with clock := k' + sEntry.clock } := by
                          simpa only [sEntryK, sEntry, sk] using
                            callEntryState_setClock s newLocals k' hclock0
                        have hArgsK : sk.evalListHOLFinite
                            (h := fun a => Classical.propDecidable
                              (sk.memaddrs a))
                            arguments = some values := by
                          have h := evalListHOLFinite_setClock s
                            (k' + s.clock) arguments
                          simpa only [sk] using h.trans hArgsL
                        have hLookK : PanSemStateFiniteExact.lookupCodeHOLFinite
                            sk.code.lookup functionName values =
                            some (calleeProgram, newLocals, returnShape) := by
                          rw [show sk.code = s.code from rfl]
                          exact hLookL
                        have hAddBody := panPropsEvaluateAddClockEq
                          calleeProgram sEntry resEvalB tB k'
                          ⟨hEvalBody, htoB⟩
                        let postK : PanSemStateFiniteExact width σ :=
                          { tB with clock := tB.clock + k' }
                        have hBodyK : evaluateHOLFiniteState sEntryK
                            calleeProgram =
                            (some (.returned retVal), postK) := by
                          rw [hEntryK]
                          have hStateIn : ({ sEntry with
                              clock := k' + sEntry.clock } :
                              PanSemStateFiniteExact width σ) =
                              { sEntry with clock := sEntry.clock + k' } := by
                            rw [Nat.add_comm]
                          rw [hStateIn]
                          have hAddBody' := hAddBody
                          rw [hresEval] at hAddBody'
                          exact hAddBody'
                        have hclockSk : sk.clock ≠ 0 := by
                          dsimp only [sk]
                          omega
                        have hParentSk := decCall_eval_returned_cont sk
                          resultVariable shape functionName arguments continuation
                          values calleeProgram newLocals returnShape retVal postK
                          hArgsK hLookK hclockSk hBodyK hs1 hs2
                        have hk' := hk k'
                        change (evaluateHOLFiniteState s
                            (.decCall resultVariable shape functionName arguments
                              continuation)).2.ffi.ioEvents =
                          (evaluateHOLFiniteState sk
                            (.decCall resultVariable shape functionName arguments
                              continuation)).2.ffi.ioEvents at hk'
                        rw [hParentCont, hParentSk] at hk'
                        dsimp only at hk'
                        let contStateK : PanSemStateFiniteExact width σ :=
                          setVarHOLFinite resultVariable retVal
                            { postK with locals := s.locals }
                        have hContKState : contStateK =
                            { contState with
                              clock := k' + contState.clock } := by
                          dsimp only [contStateK, contState, postK,
                            setVarHOLFinite]
                          rw [Nat.add_comm tB.clock k']
                        rw [← hContKState]
                        exact hk'
                      have hleT : tB.clock ≤ sEntry.clock := by
                        have h := evaluateHOLFiniteState_clock_le
                          sEntry calleeProgram
                        rw [hEvalBody] at h
                        exact h
                      have hContClockLt : contState.clock < s.clock := by
                        have hclockH : contState.clock = tB.clock := rfl
                        have hEntryClock : sEntry.clock = s.clock - 1 := rfl
                        rw [hclockH]
                        omega
                      have hContRel := btRel_of_clock_lt
                        (.decCall resultVariable shape functionName arguments
                          continuation)
                        continuation s contState hContClockLt
                      have hContIH := ih (continuation, contState) hContRel
                      have hContEq := hContIH hkContinuation hdivCont
                      have hTraceCalleeFwd : fromList tB.ffi.ioEvents =
                          lappendHOL (fromList s.ffi.ioEvents)
                            (holTracePrefix (btFs s)
                              (btTree calleeProgram (bstHOL sEntry))) := by
                        have h := holEvaluateNondivTraceEq calleeProgram sEntry
                          resEvalB tB ⟨hEvalBody, htoB⟩
                        simpa only [btFs, btTree, sEntry,
                          callEntryStateHOLFinite] using h
                      have hKtrace : holTracePrefix fsAfter
                          (K (.inr (some (.returned retVal), stC))) =
                          holTracePrefix (btFs contState)
                            (btTree continuation (bstHOL contState)) := by
                        rw [hKrEq, holTracePrefixTau, hFsCont, hContBst]
                        exact holTracePrefixBindDiv fsAfter
                          (btTree continuation contStateB) KretC hdivContSt
                      have hTraceParent : holTracePrefix (btFs s)
                          (btTree (.decCall resultVariable shape functionName
                            arguments continuation) (bstHOL s)) =
                          lappendHOL
                            (holTracePrefix (btFs s)
                              (btTree calleeProgram (bstHOL sEntry)))
                            (holTracePrefix (btFs contState)
                              (btTree continuation (bstHOL contState))) := by
                        rw [hTreeEq, holTracePrefixTau]
                        have hApp := holTracePrefixBindAppend (btFs s)
                          (btTree calleeProgram (bstHOL sEntry))
                          (.inr (some (.returned retVal), stC))
                          K ⟨n, hLr⟩
                        rw [hApp]
                        rw [show ((btFs s).1, (holCompFfi (btFs s)
                            (btTree calleeProgram (bstHOL sEntry))).2) =
                            fsAfter from rfl]
                        rw [hKtrace]
                      rw [hTraceParent, ← lappendHOL_assoc,
                        ← hTraceCalleeFwd]
                      have hParentContIO :
                          (evaluateHOLFiniteState s
                            (.decCall resultVariable shape functionName
                              arguments continuation)).2.ffi.ioEvents =
                            (evaluateHOLFiniteState contState
                              continuation).2.ffi.ioEvents := by
                        rw [hParentCont]
                      rw [hParentContIO]
                      have hContEq' := hContEq
                      dsimp only at hContEq'
                      simpa only [contState, setVarHOLFinite] using hContEq'
                · rw [ite_eq_right hshape] at hdivK
                  exact ((holDivRet _ _).mp hdivK).elim
  intro p s
  exact hmain (p, s)

/-- HOL `bounded_trace_eq` (`pan_itreeEquivProofScript.sml:2311`): if the
    evaluation's FFI event log is stable under adding clock, a divergent
    interaction tree's trace is the suffix of that evaluation's final log.
    Proof-length note: HOL's proof is about 773 lines using `rpt (TOP_CASE_TAC
    >> fs[])`; the Lean proof is longer than the 2x budget because the
    well-founded recursion over `(clock, sizeOf p)`, every evaluator branch,
    the clock-completion steps via `evaluate_min_clock`, and the per-constructor
    `mrec`/handler reductions are explicit. No premise or case is omitted. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "bounded_trace_eq" 2311
  (words_as_type_indexed_bitvec)]
theorem holBoundedTraceEq {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (h : (∀ k' : Nat,
        (evaluateHOLFiniteState s p).2.ffi.ioEvents =
          (evaluateHOLFiniteState
            { s with clock := k' + s.clock } p).2.ffi.ioEvents) ∧
      holDiv (s.ffi.oracle, s.ffi.ffiState)
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))) :
    lappendHOL (fromList s.ffi.ioEvents)
        (holTracePrefix (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))) =
      fromList (evaluateHOLFiniteState s p).2.ffi.ioEvents := by
  have : Nonempty σ := ⟨s.ffi.ffiState⟩
  simpa only [btFs, btTree] using
    boundedTraceAll (width := width) (σ := σ) p s h.1 h.2

end Flapjack