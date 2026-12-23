module

public import Flapjack.Pancake.Semantics.PanItree.EquivTimeoutAddClock

@[expose] public section

/-!
# `pan_itreeEquivProof`: timeout traces are prefixes of the interaction-tree trace

HOL `pan_itreeEquivProofScript.sml:950` `timeout_div_LPREFIX`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.Basis.Pure.MlString
open Flapjack.HolLList
open PanSemStateFiniteExact

private noncomputable abbrev timeoutTree {width : Nat} [NeZero width]
    (p : ProgHOL width) (state : PanBStateFiniteExact width) : HolPtree width :=
  hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p state

private noncomputable abbrev timeoutFs {σ : Type} {width : Nat} [NeZero width]
    (s : PanSemStateFiniteExact width σ) : HolFst σ :=
  (s.ffi.oracle, s.ffi.ffiState)

private theorem lprefix_lappend_right {α : Type} {A X : HolLList α}
    (Y : HolLList α) (h : lprefix A X) : lprefix A (lappendHOL X Y) := by
  exact lprefix_trans h ((lprefix_append_iff X (lappendHOL X Y)).mpr ⟨Y, rfl⟩)

theorem tracePrefix_bind_tau_decomp {σ : Type} {width : Nat} [NeZero width]
    [Nonempty σ] {fs : HolFst σ} {T : HolPtree width}
    {K : PanItreePayload width → HolPtree width} :
    ∃ Z : HolLList HolIoEvent,
      holTracePrefix fs (tau (holBind T K)) =
        lappendHOL (holTracePrefix fs T) Z := by
  rw [holTracePrefixTau]
  by_cases hT : holDiv fs T
  · exact ⟨lnil, by rw [holTracePrefixBindDiv fs T K hT, lappendHOL_nil_2nd]⟩
  · obtain ⟨n, r, hr⟩ := (holNondivEqRet fs T).mp hT
    obtain ⟨s', hcomp⟩ := holCompFfi_of_ltree_ret hr
    exact ⟨_, holTracePrefix_bind_ret hr hcomp⟩

theorem tracePrefix_tau_bind_of_always_ret {σ : Type} {width : Nat}
    [NeZero width] [Nonempty σ] {fs : HolFst σ} {T : HolPtree width}
    {K : PanItreePayload width → HolPtree width}
    (hKret : ∀ r, ∃ z, K r = ret z) :
    holTracePrefix fs (tau (holBind T K)) = holTracePrefix fs T := by
  rw [holTracePrefixTau]
  by_cases hT : holDiv fs T
  · exact holTracePrefixBindDiv fs T K hT
  · obtain ⟨n, r, hr⟩ := (holNondivEqRet fs T).mp hT
    obtain ⟨s', hcomp⟩ := holCompFfi_of_ltree_ret hr
    rw [holTracePrefix_bind_ret hr hcomp]
    obtain ⟨z, hz⟩ := hKret r
    rw [hz, (holTracePrefixSimps (fs.1, s')).1 z, lappendHOL_nil_2nd]

private theorem timeoutLPrefixOfNondivTree {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (t : PanSemStateFiniteExact width σ)
    (hEval : evaluateHOLFiniteState s p = (some .timeOut, t))
    (hnondiv : ¬ holDiv (timeoutFs s) (timeoutTree p (bstHOL s))) :
    lprefix (fromList t.ffi.ioEvents)
      (lappendHOL (fromList s.ffi.ioEvents)
        (holTracePrefix (timeoutFs s) (timeoutTree p (bstHOL s)))) := by
  classical
  have : Nonempty σ := ⟨s.ffi.ffiState⟩
  obtain ⟨n, r, hr⟩ :=
    (holNondivEqRet (timeoutFs s) (timeoutTree p (bstHOL s))).mp hnondiv
  obtain ⟨k, q, t', hEvalK, -, hq, l, hIo⟩ :=
    holNondivTimeoutAddClock p s t (timeoutFs s) n r
      ⟨hEval, hr, rfl, rfl⟩
  have hTrace := holEvaluateNondivTraceEq p
    { s with clock := s.clock + k } q t' ⟨hEvalK, hq⟩
  have hTrace' : fromList t'.ffi.ioEvents =
      lappendHOL (fromList s.ffi.ioEvents)
        (holTracePrefix (timeoutFs s) (timeoutTree p (bstHOL s))) := by
    simpa only [timeoutFs, timeoutTree, bstHOL_setClock] using hTrace
  have hprefList : t.ffi.ioEvents <+: t'.ffi.ioEvents := by
    rw [hIo]
    exact ⟨l, rfl⟩
  have hpref : lprefix (fromList t.ffi.ioEvents) (fromList t'.ffi.ioEvents) :=
    (lprefix_fromList _ _).mpr hprefList
  rw [hTrace'] at hpref
  exact hpref

private theorem liftTimeoutHead {σ : Type} {width : Nat} [NeZero width]
    [Nonempty σ] {fs : HolFst σ} {T : HolPtree width}
    {K : PanItreePayload width → HolPtree width}
    {tEvents sEvents : List HolIoEvent}
    (hHead : lprefix (fromList tEvents)
      (lappendHOL (fromList sEvents) (holTracePrefix fs T))) :
    lprefix (fromList tEvents)
      (lappendHOL (fromList sEvents) (holTracePrefix fs (tau (holBind T K)))) := by
  obtain ⟨Z, hZ⟩ := tracePrefix_bind_tau_decomp (fs := fs) (T := T) (K := K)
  rw [hZ, ← lappendHOL_assoc]
  exact lprefix_lappend_right Z hHead

private theorem evalForwardFacts {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
    (hEval : evaluateHOLFiniteState s p = (res, t))
    (hnt : res ≠ some .timeOut) :
    (∃ n : Nat, holLtree (γ := PanItreePayload width) (timeoutFs s)
        (timeoutTree p (bstHOL s)) =
        (tau^[n]) (ret (.inr (res, bstHOL t)))) ∧
    holCompFfi (timeoutFs s) (timeoutTree p (bstHOL s)) =
      (ret (.inr (res, bstHOL t)), t.ffi.ffiState) ∧
    fromList t.ffi.ioEvents =
      lappendHOL (fromList s.ffi.ioEvents)
        (holTracePrefix (timeoutFs s) (timeoutTree p (bstHOL s))) := by
  simpa only [timeoutFs, timeoutTree, evalFst, evalTree] using
    evalForwardSpec_all (width := width) (σ := σ) p s res t hEval hnt

private abbrev TimeoutLPrefixP {width : Nat} {σ : Type} [NeZero width]
    (ps : ProgHOL width × PanSemStateFiniteExact width σ) : Prop :=
  ∀ t : PanSemStateFiniteExact width σ,
    evaluateHOLFiniteState ps.2 ps.1 = (some .timeOut, t) →
      lprefix (fromList t.ffi.ioEvents)
        (lappendHOL (fromList ps.2.ffi.ioEvents)
          (holTracePrefix (timeoutFs ps.2) (timeoutTree ps.1 (bstHOL ps.2))))

private theorem timeoutLPrefixOfEval {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (t : PanSemStateFiniteExact width σ)
    (hEval : evaluateHOLFiniteState s p = (some .timeOut, t)) :
    lprefix (fromList t.ffi.ioEvents)
      (lappendHOL (fromList s.ffi.ioEvents)
        (holTracePrefix (timeoutFs s) (timeoutTree p (bstHOL s)))) := by
  classical
  have : Nonempty σ := ⟨s.ffi.ffiState⟩
  have hAll : ∀ (p : ProgHOL width) (s : PanSemStateFiniteExact width σ),
      TimeoutLPrefixP (width := width) (σ := σ) (p, s) := by
    refine evaluateIndHOL (P := TimeoutLPrefixP (width := width) (σ := σ)) ?_
    refine ⟨?skip, ?dec, ?assign, ?primitive, ?store, ?store32, ?storeByte,
      ?shMemLoad, ?shMemStore, ?seq, ?ite, ?brk, ?cont, ?whl, ?ret, ?rai,
      ?tick, ?annot, ?call, ?decCall, ?ext⟩
    case skip =>
      intro s t hEval
      simp only [evaluateHOLFiniteState_skip] at hEval
      simp at hEval
    case dec =>
      intro v sh e prog s ih t hEval
      rw [evaluateHOLFiniteState_dec_total] at hEval
      dsimp only at hEval
      rw [evalExact_bstate_classical s e] at hEval
      cases hinit : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e with
      | none =>
          simp only [hinit] at hEval
          simp_all
      | some value =>
          simp only [hinit] at hEval
          cases hs : shapeEqHOL sh (shapeOfHOLExact value) with
          | false =>
              simp only [hs, Bool.false_eq_true, ite_false] at hEval
              simp_all
          | true =>
              simp only [hs, ite_true] at hEval
              try dsimp only at hEval
              obtain ⟨resB, tB, hbody⟩ : ∃ resB tB,
                  evaluateHOLFiniteState (setVarHOLFinite v value s) prog = (resB, tB) :=
                ⟨_, _, Prod.mk.eta.symm⟩
              rw [hbody] at hEval
              try dsimp only at hEval
              have hresB : resB = some .timeOut := (Prod.mk.inj hEval).1
              have htEq : ({ tB with
                  locals := HolFiniteMapExact.resVarEq tB.locals
                    (v, s.locals.lookup v) } :
                  PanSemStateFiniteExact width σ) = t := (Prod.mk.inj hEval).2
              have hInitEx : @evalHOLExact width σ ‹NeZero width› s.toExact
                  (fun a => Classical.propDecidable (s.memaddrs a)) e = some value := by
                rw [evalExact_bstate_classical]
                exact hinit
              have hShape : sh = shapeOfHOLExact value :=
                (shapeEqHOL_eq_true sh (shapeOfHOLExact value)).mp hs
              have hbodyState : ({ s with locals := s.locals.update (v, value) } :
                  PanSemStateFiniteExact width σ) = setVarHOLFinite v value s := rfl
              have hbodyTimeOut : evaluateHOLFiniteState
                  ({ s with locals := s.locals.update (v, value) } :
                    PanSemStateFiniteExact width σ) prog =
                  (some .timeOut, tB) := by
                rw [hbodyState, hbody, hresB]
              have hIH := ih value ⟨hInitEx, hShape⟩ tB hbodyTimeOut
              let K : PanItreePayload width → HolPtree width := fun a =>
                ret (.inr (match a with
                  | .inl _ => (some .error, bstHOL s)
                  | .inr (result, state') =>
                      (result, { state' with
                        locals := PanSemStateFiniteExact.resVarHOLFinite state'.locals
                          (v, (bstHOL s).locals.lookup v) })))
              have hTreeEq : timeoutTree (.dec v sh e prog) (bstHOL s) =
                  tau (holBind (timeoutTree prog (setVarBState v value (bstHOL s))) K) := by
                rw [timeoutTree,
                  @holMrecDec width ‹NeZero width› v sh e prog (bstHOL s)
                    (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                simp only [hinit, shapeEqHOL_comm', hs]
                rfl
              have hTraceParent : holTracePrefix (timeoutFs s)
                  (timeoutTree (.dec v sh e prog) (bstHOL s)) =
                  holTracePrefix (timeoutFs s)
                    (timeoutTree prog (setVarBState v value (bstHOL s))) := by
                rw [hTreeEq]
                exact tracePrefix_tau_bind_of_always_ret (fs := timeoutFs s)
                  (T := timeoutTree prog (setVarBState v value (bstHOL s))) (K := K)
                  (by
                    intro r
                    exact ⟨_, rfl⟩)
              have htFfi : t.ffi = tB.ffi := by
                rw [← htEq]
              have hBst : bstHOL ({ s with locals := s.locals.update (v, value) } :
                  PanSemStateFiniteExact width σ) =
                  setVarBState v value (bstHOL s) := by
                simpa only [setVarHOLFinite] using bstHOL_setVar (σ := σ) v value s
              have hIH' : lprefix (fromList t.ffi.ioEvents)
                  (lappendHOL (fromList s.ffi.ioEvents)
                    (holTracePrefix (timeoutFs s)
                      (timeoutTree prog (setVarBState v value (bstHOL s))))) := by
                rw [htFfi]
                simpa only [timeoutFs, timeoutTree, hBst] using hIH
              rw [hTraceParent]
              exact hIH'
    case assign =>
      intro vk v src s t hEval
      rw [evaluateHOLFiniteState_assign, evalExact_bstate_classical s src] at hEval
      cases hv : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) src with
      | none =>
          simp only [hv] at hEval
          simp at hEval
      | some value =>
          simp only [hv] at hEval
          cases hvalid : isValidValueHOLFinite s vk v value with
          | false =>
              simp only [hvalid, Bool.false_eq_true, ite_false] at hEval
              simp at hEval
          | true =>
              simp only [hvalid, ite_true] at hEval
              simp at hEval
    case primitive =>
      intro v pop es s t hEval
      rw [evaluateHOLFiniteState_primitive, evalList_bstate_classical s es] at hEval
      cases hv : es.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e) with
      | none =>
          simp only [hv] at hEval
          simp at hEval
      | some values =>
          simp only [hv] at hEval
          cases hp : panPrimopHOLExact pop values with
          | none =>
              simp only [hp] at hEval
              simp at hEval
          | some value =>
              simp only [hp] at hEval
              cases hvalid : isValidValueHOLFinite s .local v value with
              | false =>
                  simp only [hvalid, Bool.false_eq_true, ite_false] at hEval
                  simp at hEval
              | true =>
                  simp only [hvalid, ite_true] at hEval
                  simp at hEval
    case store =>
      intro dst src s t hEval
      rw [evaluateHOLFiniteState_store, evalExact_bstate_classical s dst] at hEval
      cases hdst : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) dst with
      | none =>
          simp only [hdst] at hEval
          simp at hEval
      | some dv =>
          simp only [hdst] at hEval
          cases dv with
          | rStruct _ =>
              simp at hEval
          | nStruct _ _ =>
              simp at hEval
          | val payload =>
              cases payload with
              | word address =>
                  rw [evalExact_bstate_classical s src] at hEval
                  cases hsrc : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) src with
                  | none =>
                      simp only [hsrc] at hEval
                      simp at hEval
                  | some sv =>
                      simp only [hsrc] at hEval
                      cases hmem : @panMemStoresHOL width _ address (flattenHOL sv) s.memaddrs
                          (fun a => Classical.propDecidable (s.memaddrs a)) s.memory with
                      | none =>
                          simp only [hmem] at hEval
                          simp at hEval
                      | some memory =>
                          simp only [hmem] at hEval
                          simp at hEval
    case store32 =>
      intro dst src s t hEval
      rw [evaluateHOLFiniteState_store32, evalExact_bstate_classical s dst] at hEval
      cases hdst : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) dst with
      | none =>
          simp only [hdst] at hEval
          simp at hEval
      | some dv =>
          simp only [hdst] at hEval
          cases dv with
          | rStruct _ =>
              simp at hEval
          | nStruct _ _ =>
              simp at hEval
          | val payload =>
              cases payload with
              | word address =>
                  rw [evalExact_bstate_classical s src] at hEval
                  cases hsrc : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) src with
                  | none =>
                      simp only [hsrc] at hEval
                      simp at hEval
                  | some sv =>
                      simp only [hsrc] at hEval
                      cases sv with
                      | rStruct _ =>
                          simp at hEval
                      | nStruct _ _ =>
                          simp at hEval
                      | val p2 =>
                          cases p2 with
                          | word value =>
                              cases hmem : @panMemStore32HOL width _ s.memory s.memaddrs
                                  (fun a => Classical.propDecidable (s.memaddrs a))
                                  s.be address (BitVec.ofNat 32 value.toNat) with
                              | none =>
                                  simp only [hmem] at hEval
                                  simp at hEval
                              | some memory =>
                                  simp only [hmem] at hEval
                                  simp at hEval
    case storeByte =>
      intro dst src s t hEval
      rw [evaluateHOLFiniteState_storeByte, evalExact_bstate_classical s dst] at hEval
      cases hdst : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) dst with
      | none =>
          simp only [hdst] at hEval
          simp at hEval
      | some dv =>
          simp only [hdst] at hEval
          cases dv with
          | rStruct _ =>
              simp at hEval
          | nStruct _ _ =>
              simp at hEval
          | val payload =>
              cases payload with
              | word address =>
                  rw [evalExact_bstate_classical s src] at hEval
                  cases hsrc : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) src with
                  | none =>
                      simp only [hsrc] at hEval
                      simp at hEval
                  | some sv =>
                      simp only [hsrc] at hEval
                      cases sv with
                      | rStruct _ =>
                          simp at hEval
                      | nStruct _ _ =>
                          simp at hEval
                      | val p2 =>
                          cases p2 with
                          | word value =>
                              cases hmem : @panMemStoreByteWord8HOL width _ s.memory
                                  s.memaddrs (fun a => Classical.propDecidable (s.memaddrs a))
                                  s.be address (BitVec.ofNat 8 value.toNat) with
                              | none =>
                                  simp only [hmem] at hEval
                                  simp at hEval
                              | some memory =>
                                  simp only [hmem] at hEval
                                  simp at hEval
    case shMemLoad =>
      intro op vk v ad s t hEval
      rw [evaluateHOLFiniteState_shMemLoad_source] at hEval
      simp only [evalHOLFinite_eq_toExact] at hEval
      rw [evalExact_bstate_classical s ad] at hEval
      cases had : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) ad with
      | none =>
          simp only [had] at hEval
          simp at hEval
      | some dv =>
          simp only [had] at hEval
          cases dv with
          | rStruct _ =>
              simp at hEval
          | nStruct _ _ =>
              simp at hEval
          | val payload =>
              cases payload with
              | word addr =>
                  cases hkv : lookupKvarHOLFinite vk v s with
                  | none =>
                      simp only [hkv] at hEval
                      simp at hEval
                  | some vv =>
                      simp only [hkv] at hEval
                      cases vv with
                      | rStruct _ =>
                          simp at hEval
                      | nStruct _ _ =>
                          simp at hEval
                      | val p2 =>
                          cases p2 with
                          | word _ =>
                              try dsimp only at hEval
                              have hres : (@shMemLoadHOLFiniteExact width σ _ width _
                                  vk v addr (nbOpHOL op) s
                                  (fun current =>
                                    Classical.propDecidable (s.shMemaddrs current))).1 =
                                  some .timeOut := (Prod.mk.inj hEval).1
                              unfold shMemLoadHOLFiniteExact at hres
                              by_cases hnb : nbOpHOL op = 0
                              · rw [ite_eq_left hnb] at hres
                                by_cases haddr : s.shMemaddrs addr
                                · rw [ite_eq_left haddr] at hres
                                  cases hc : callFFIHOL s.ffi (.sharedMem .mappedRead)
                                      [BitVec.ofNat 8 (nbOpHOL op)]
                                      (panWordToBytesHOL addr false) with
                                  | final event =>
                                      simp only [hc] at hres
                                      simp at hres
                                  | ret newFfi newBytes =>
                                      simp only [hc] at hres
                                      simp at hres
                                · rw [ite_eq_right haddr] at hres
                                  simp at hres
                              · rw [ite_eq_right hnb] at hres
                                by_cases haddr : s.shMemaddrs (panByteAlignHOL addr)
                                · rw [ite_eq_left haddr] at hres
                                  cases hc : callFFIHOL s.ffi (.sharedMem .mappedRead)
                                      [BitVec.ofNat 8 (nbOpHOL op)]
                                      (panWordToBytesHOL addr false) with
                                  | final event =>
                                      simp only [hc] at hres
                                      simp at hres
                                  | ret newFfi newBytes =>
                                      simp only [hc] at hres
                                      simp at hres
                                · rw [ite_eq_right haddr] at hres
                                  simp at hres
    case shMemStore =>
      intro op ad e s t hEval
      rw [evaluateHOLFiniteState_shMemStore_total] at hEval
      dsimp only at hEval
      rw [evalExact_bstate_classical s ad, evalExact_bstate_classical s e] at hEval
      cases haddress : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) ad with
      | none =>
          simp only [haddress] at hEval
          simp at hEval
      | some av =>
          simp only [haddress] at hEval
          cases av with
          | rStruct _ =>
              simp at hEval
          | nStruct _ _ =>
              simp at hEval
          | val p =>
              cases p with
              | word addr =>
                  cases hvalue : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e with
                  | none =>
                      simp only [hvalue] at hEval
                      simp at hEval
                  | some vv =>
                      simp only [hvalue] at hEval
                      cases vv with
                      | rStruct _ =>
                          simp at hEval
                      | nStruct _ _ =>
                          simp at hEval
                      | val p2 =>
                          cases p2 with
                          | word bytes =>
                              try dsimp only at hEval
                              have hres : (@shMemStoreHOLExact width σ _
                                  s.toExact _
                                  bytes addr (nbOpHOL op)).1 =
                                  some .timeOut := (Prod.mk.inj hEval).1
                              unfold shMemStoreHOLExact at hres
                              by_cases hnb : nbOpHOL op = 0
                              · rw [ite_eq_left hnb] at hres
                                by_cases haddr : s.shMemaddrs addr
                                · rw [ite_eq_left haddr] at hres
                                  cases hc : callFFIHOL s.ffi (.sharedMem .mappedWrite)
                                      [BitVec.ofNat 8 (nbOpHOL op)]
                                      (panWordToBytesHOL bytes false ++
                                        panWordToBytesHOL addr false) with
                                  | final event =>
                                      simp only [hc] at hres
                                      simp at hres
                                  | ret newFfi newBytes =>
                                      simp only [hc] at hres
                                      simp at hres
                                · rw [ite_eq_right haddr] at hres
                                  simp at hres
                              · rw [ite_eq_right hnb] at hres
                                by_cases haddr : s.shMemaddrs (panByteAlignHOL addr)
                                · rw [ite_eq_left haddr] at hres
                                  cases hc : callFFIHOL s.ffi (.sharedMem .mappedWrite)
                                      [BitVec.ofNat 8 (nbOpHOL op)]
                                      ((panWordToBytesHOL bytes false).take (nbOpHOL op) ++
                                        panWordToBytesHOL addr false) with
                                  | final event =>
                                      simp only [hc] at hres
                                      simp at hres
                                  | ret newFfi newBytes =>
                                      simp only [hc] at hres
                                      simp at hres
                                · rw [ite_eq_right haddr] at hres
                                  simp at hres
    case seq =>
      intro first second s ih t hEval
      rw [evaluateHOLFiniteState_seq_line780] at hEval
      dsimp only at hEval
      let K2 : PanItreePayload width → HolPtree width := fun a' =>
        ret (.inr (match a' with
          | .inl _ => (some .error, bstHOL s)
          | .inr answer => answer))
      let K : PanItreePayload width → HolPtree width := fun a =>
        match a with
        | .inl _ => ret (.inr (some .error, bstHOL s))
        | .inr (result, state') =>
            match result with
            | none => tau (holBind (timeoutTree second state') K2)
            | some result => ret (.inr (some result, state'))
      have hTreeEq : timeoutTree (.seq first second) (bstHOL s) =
          tau (holBind (timeoutTree first (bstHOL s)) K) := by
        rw [timeoutTree, @holMrecSeq width ‹NeZero width› first second (bstHOL s)]
        rfl
      cases hFirst : evaluateHOLFiniteState s first with
      | mk res1 t1 =>
        rw [hFirst] at hEval
        dsimp only at hEval
        cases res1 with
        | none =>
            have hFacts := evalForwardFacts first s none t1 hFirst
              (by
                intro h
                cases h)
            rcases hFacts with ⟨⟨n1, hL1⟩, hComp1, hTrace1⟩
            have hOra1 := evalOraclePreserved first s none t1 hFirst
            have hFsT1 : ((timeoutFs s).1, t1.ffi.ffiState) = timeoutFs t1 := by
              simp [timeoutFs, hOra1]
            have hTraceBind := holTracePrefix_bind_ret (k := K) hL1 hComp1
            have hTraceBind' : holTracePrefix (timeoutFs s)
                (holBind (timeoutTree first (bstHOL s)) K) =
                lappendHOL (holTracePrefix (timeoutFs s) (timeoutTree first (bstHOL s)))
                  (holTracePrefix (timeoutFs t1) (K (.inr (none, bstHOL t1)))) := by
              simpa only [hFsT1] using hTraceBind
            have hKRed : K (.inr (none, bstHOL t1)) =
                tau (holBind (timeoutTree second (bstHOL t1)) K2) := rfl
            obtain ⟨Z, hZ⟩ := tracePrefix_bind_tau_decomp (fs := timeoutFs t1)
              (T := timeoutTree second (bstHOL t1)) (K := K2)
            have hKTrace : holTracePrefix (timeoutFs t1) (K (.inr (none, bstHOL t1))) =
                lappendHOL (holTracePrefix (timeoutFs t1)
                  (timeoutTree second (bstHOL t1))) Z := by
              rw [hKRed]
              exact hZ
            have hIH2 := ih.1 none t1 ⟨hFirst.symm, rfl⟩ t hEval
            rw [hTreeEq, holTracePrefixTau, hTraceBind', hKTrace]
            rw [← lappendHOL_assoc, ← hTrace1, ← lappendHOL_assoc]
            exact lprefix_lappend_right Z hIH2
        | some res =>
            have hEq := Prod.mk.inj hEval
            have hres : res = .timeOut := Option.some.inj hEq.1
            have ht : t = t1 := hEq.2.symm
            rw [hres] at hFirst
            have hIH1 := ih.2 t1 hFirst
            rw [ht, hTreeEq]
            exact liftTimeoutHead (fs := timeoutFs s)
              (T := timeoutTree first (bstHOL s)) (K := K) hIH1
    case ite =>
      intro guard thenBranch elseBranch s ih t hEval
      rw [evaluateHOLFiniteState_ite] at hEval
      rw [evalExact_bstate_classical s guard] at hEval
      cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
      | none =>
          simp only [hg] at hEval
          simp_all
      | some value =>
          cases value with
          | val wordValue =>
              cases wordValue with
              | word w =>
                  simp only [hg] at hEval
                  have hGuardEx : @evalHOLExact width σ ‹NeZero width› s.toExact
                      (fun a => Classical.propDecidable (s.memaddrs a)) guard =
                      some (.val (.word w)) := by
                    rw [evalExact_bstate_classical]
                    exact hg
                  have hBranch := ih (.val (.word w)) (.word w) w ⟨hGuardEx, rfl, rfl⟩
                  let K : PanItreePayload width → HolPtree width := fun a =>
                    ret (.inr (match a with
                      | .inl _ => (some .error, bstHOL s)
                      | .inr answer => answer))
                  by_cases hw : w = 0
                  · rw [ite_eq_left hw] at hEval
                    have hIHb : TimeoutLPrefixP (width := width) (σ := σ)
                        (elseBranch, s) := by
                      have hif : (if w ≠ 0 then thenBranch else elseBranch) = elseBranch := by
                        rw [ite_eq_right]
                        intro hne
                        exact hne hw
                      rw [hif] at hBranch
                      exact hBranch
                    have hTreeEq : timeoutTree (.ite guard thenBranch elseBranch) (bstHOL s) =
                        tau (holBind (timeoutTree elseBranch (bstHOL s)) K) := by
                      rw [timeoutTree,
                        @holMrecIf width ‹NeZero width› guard thenBranch elseBranch (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hg]
                      have hnot : ¬ (w ≠ 0) := by
                        intro hne
                        exact hne hw
                      rw [ite_eq_right hnot]
                      rfl
                    have hTraceParent : holTracePrefix (timeoutFs s)
                        (timeoutTree (.ite guard thenBranch elseBranch) (bstHOL s)) =
                        holTracePrefix (timeoutFs s) (timeoutTree elseBranch (bstHOL s)) := by
                      rw [hTreeEq]
                      exact tracePrefix_tau_bind_of_always_ret (fs := timeoutFs s)
                        (T := timeoutTree elseBranch (bstHOL s)) (K := K)
                        (by
                          intro r
                          exact ⟨_, rfl⟩)
                    rw [hTraceParent]
                    exact hIHb t hEval
                  · rw [ite_eq_right hw] at hEval
                    have hne : w ≠ 0 := hw
                    have hIHb : TimeoutLPrefixP (width := width) (σ := σ)
                        (thenBranch, s) := by
                      have hif : (if w ≠ 0 then thenBranch else elseBranch) = thenBranch := by
                        rw [ite_eq_left hne]
                      rw [hif] at hBranch
                      exact hBranch
                    have hTreeEq : timeoutTree (.ite guard thenBranch elseBranch) (bstHOL s) =
                        tau (holBind (timeoutTree thenBranch (bstHOL s)) K) := by
                      rw [timeoutTree,
                        @holMrecIf width ‹NeZero width› guard thenBranch elseBranch (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hg]
                      rw [ite_eq_left hne]
                      rfl
                    have hTraceParent : holTracePrefix (timeoutFs s)
                        (timeoutTree (.ite guard thenBranch elseBranch) (bstHOL s)) =
                        holTracePrefix (timeoutFs s) (timeoutTree thenBranch (bstHOL s)) := by
                      rw [hTreeEq]
                      exact tracePrefix_tau_bind_of_always_ret (fs := timeoutFs s)
                        (T := timeoutTree thenBranch (bstHOL s)) (K := K)
                        (by
                          intro r
                          exact ⟨_, rfl⟩)
                    rw [hTraceParent]
                    exact hIHb t hEval
          | rStruct fields =>
              simp only [hg] at hEval
              simp_all
          | nStruct name fields =>
              simp only [hg] at hEval
              simp_all
    case brk =>
      intro s t hEval
      simp only [evaluateHOLFiniteState_break] at hEval
      simp at hEval
    case cont =>
      intro s t hEval
      simp only [evaluateHOLFiniteState_continue] at hEval
      simp at hEval
    case whl =>
      intro guard body s ih t hEval
      rw [evaluateHOLFiniteState_while_fixClockRewrite] at hEval
      simp only [evalHOLFinite_eq_toExact] at hEval
      rw [evalExact_bstate_classical s guard] at hEval
      cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
      | none =>
          simp only [hg] at hEval
          simp at hEval
      | some gv =>
          simp only [hg] at hEval
          cases gv with
          | rStruct _ =>
              simp at hEval
          | nStruct _ _ =>
              simp at hEval
          | val p =>
              cases p with
              | word w =>
                  dsimp only at hEval
                  by_cases hwnz : w ≠ 0
                  · by_cases hclock : s.clock = 0
                    · rw [ite_eq_left hwnz, ite_eq_left hclock] at hEval
                      have ht : t = emptyLocalsHOLFinite s := (Prod.mk.inj hEval).2.symm
                      rw [ht]
                      have hffi : (emptyLocalsHOLFinite s).ffi = s.ffi := rfl
                      rw [hffi]
                      exact (lprefix_append_iff _ _).mpr ⟨_, rfl⟩
                    · rw [ite_eq_left hwnz, ite_eq_right hclock] at hEval
                      let s0 : PanSemStateFiniteExact width σ := decClockHOLFinite s
                      have hGuardEx : @evalHOLExact width σ ‹NeZero width› s.toExact
                          (fun a => Classical.propDecidable (s.memaddrs a)) guard =
                          some (.val (.word w)) := by
                        rw [evalExact_bstate_classical s guard]
                        exact hg
                      let K : PanItreePayload width → HolPtree width := fun a =>
                        match a with
                        | .inl _ => ret (.inr (some .error, bstHOL s))
                        | .inr (result, state') =>
                            match result with
                            | none => tau (timeoutTree (.while guard body) state')
                            | some .break => ret (.inr (none, state'))
                            | some .continue =>
                                tau (timeoutTree (.while guard body) state')
                            | _ => ret (.inr (result, state'))
                      have hTreeEq : timeoutTree (.while guard body) (bstHOL s) =
                          tau (holBind (timeoutTree body (bstHOL s)) K) := by
                        rw [timeoutTree,
                          @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
                            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                        simp only [hg]
                        rw [ite_eq_right hwnz]
                        rfl
                      have finishLoop : ∀ (resB : Option (PanSemResultExact width))
                          (tB : PanSemStateFiniteExact width σ),
                          evaluateHOLFiniteState s0 body = (resB, tB) →
                          resB ≠ some .timeOut →
                          (resB = none ∨ resB = some .continue) →
                          TimeoutLPrefixP (width := width) (σ := σ)
                            (.while guard body, tB) →
                          evaluateHOLFiniteState tB (.while guard body) =
                            (some .timeOut, t) →
                          lprefix (fromList t.ffi.ioEvents)
                            (lappendHOL (fromList s.ffi.ioEvents)
                              (holTracePrefix (timeoutFs s)
                                (timeoutTree (.while guard body) (bstHOL s)))) := by
                        intro resB tB hbody hntB hres hIHloop hEvalLoop
                        have hS0Ffi : (decClockHOLFinite s).ffi = s.ffi := rfl
                        have hS0Bst : bstHOL (decClockHOLFinite s) = bstHOL s := rfl
                        obtain ⟨⟨nB, hLB⟩, hCompB, hTraceB⟩ :=
                          evalForwardFacts body s0 resB tB hbody hntB
                        have hLB' : holLtree (γ := PanItreePayload width) (timeoutFs s)
                            (timeoutTree body (bstHOL s)) =
                            (tau^[nB]) (ret (.inr (resB, bstHOL tB))) := by
                          simpa only [s0, timeoutFs, timeoutTree, hS0Ffi, hS0Bst]
                            using hLB
                        have hCompB' : holCompFfi (timeoutFs s)
                            (timeoutTree body (bstHOL s)) =
                            (ret (.inr (resB, bstHOL tB)), tB.ffi.ffiState) := by
                          simpa only [s0, timeoutFs, timeoutTree, hS0Ffi, hS0Bst]
                            using hCompB
                        have hTraceB' : fromList tB.ffi.ioEvents =
                            lappendHOL (fromList s.ffi.ioEvents)
                              (holTracePrefix (timeoutFs s)
                                (timeoutTree body (bstHOL s))) := by
                          simpa only [s0, timeoutFs, timeoutTree, hS0Ffi, hS0Bst]
                            using hTraceB
                        have hOraEq : tB.ffi.oracle = s.ffi.oracle := by
                          have ho := evalOraclePreserved body s0 resB tB hbody
                          simpa only [s0, decClockHOLFinite] using ho
                        have hFsTB : ((timeoutFs s).1, tB.ffi.ffiState) =
                            timeoutFs tB := by
                          simp [timeoutFs, hOraEq]
                        have hTraceBind := holTracePrefix_bind_ret (k := K) hLB' hCompB'
                        have hTraceBind' : holTracePrefix (timeoutFs s)
                            (holBind (timeoutTree body (bstHOL s)) K) =
                            lappendHOL (holTracePrefix (timeoutFs s)
                              (timeoutTree body (bstHOL s)))
                              (holTracePrefix (timeoutFs tB)
                                (K (.inr (resB, bstHOL tB)))) := by
                          simpa only [hFsTB] using hTraceBind
                        have hKred : K (.inr (resB, bstHOL tB)) =
                            tau (timeoutTree (.while guard body) (bstHOL tB)) := by
                          rcases hres with rfl | rfl
                          · rfl
                          · rfl
                        have hKTrace : holTracePrefix (timeoutFs tB)
                            (K (.inr (resB, bstHOL tB))) =
                            holTracePrefix (timeoutFs tB)
                              (timeoutTree (.while guard body) (bstHOL tB)) := by
                          rw [hKred, holTracePrefixTau]
                        rw [hTreeEq, holTracePrefixTau, hTraceBind', hKTrace]
                        rw [← lappendHOL_assoc, ← hTraceB']
                        exact hIHloop t hEvalLoop
                      cases hbody : evaluateHOLFiniteState s0 body with
                      | mk resB tB =>
                          rw [hbody] at hEval
                          dsimp only at hEval
                          cases resB with
                          | none =>
                              dsimp only at hEval
                              have hIHloop := ih.2.1 (.val (.word w)) (.word w) w
                                none tB ⟨hGuardEx, rfl, rfl, hwnz, hclock,
                                  hbody.symm, rfl⟩
                              exact finishLoop none tB hbody
                                (by
                                  intro h
                                  cases h)
                                (Or.inl rfl) hIHloop hEval
                          | some res =>
                              cases res with
                              | «continue» =>
                                  dsimp only at hEval
                                  have hIHloop := ih.1 (.val (.word w)) (.word w) w
                                    (some .continue) tB (.continue)
                                    ⟨hGuardEx, rfl, rfl, hwnz, hclock,
                                      hbody.symm, rfl, rfl⟩
                                  exact finishLoop (some .continue) tB hbody
                                    (by
                                      intro h
                                      injection h with h'
                                      cases h')
                                    (Or.inr rfl) hIHloop hEval
                              | «break» =>
                                  simp at hEval
                              | timeOut =>
                                  dsimp only at hEval
                                  have htEq := Prod.mk.inj hEval
                                  have ht : t = tB := htEq.2.symm
                                  have hIHbody := ih.2.2 (.val (.word w)) (.word w) w
                                    ⟨hGuardEx, rfl, rfl, hwnz, hclock⟩
                                  have hbodyTO : evaluateHOLFiniteState s0 body =
                                      (some .timeOut, tB) := by
                                    rw [hbody]
                                  have hHead := hIHbody tB hbodyTO
                                  have hS0Ffi : (decClockHOLFinite s).ffi = s.ffi := rfl
                                  have hS0Bst : bstHOL (decClockHOLFinite s) = bstHOL s := rfl
                                  have hHead' : lprefix (fromList t.ffi.ioEvents)
                                      (lappendHOL (fromList s.ffi.ioEvents)
                                        (holTracePrefix (timeoutFs s)
                                          (timeoutTree body (bstHOL s)))) := by
                                    rw [ht]
                                    simpa only [s0, timeoutFs, timeoutTree, hS0Ffi, hS0Bst]
                                      using hHead
                                  rw [hTreeEq]
                                  exact liftTimeoutHead (fs := timeoutFs s)
                                    (T := timeoutTree body (bstHOL s)) (K := K) hHead'
                              | error =>
                                  simp at hEval
                              | returned _ =>
                                  simp at hEval
                              | exception _ _ =>
                                  simp at hEval
                              | finalFfi _ =>
                                  simp at hEval
                  · rw [ite_eq_right hwnz] at hEval
                    simp at hEval
    case ret =>
      intro e s t hEval
      rw [evaluateHOLFiniteState_return, evalExact_bstate_classical s e] at hEval
      cases hv : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e with
      | none =>
          simp only [hv] at hEval
          simp at hEval
      | some value =>
          simp only [hv] at hEval
          by_cases hsize : Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL
              s.structs (shapeOfHOLExact value) ≤ 32
          · rw [ite_eq_left hsize] at hEval
            simp at hEval
          · rw [ite_eq_right hsize] at hEval
            simp at hEval
    case rai =>
      intro eid e s t hEval
      rw [evaluateHOLFiniteState_raise, evalExact_bstate_classical s e] at hEval
      cases hsl : s.eshapes.lookup eid with
      | none =>
          cases hv : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e with
          | none =>
              simp only [hsl, hv] at hEval
              simp at hEval
          | some value =>
              simp only [hsl, hv] at hEval
              simp at hEval
      | some shape =>
          cases hv : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e with
          | none =>
              simp only [hsl, hv] at hEval
              simp at hEval
          | some value =>
              simp only [hsl, hv] at hEval
              let condition : Prop := shapeOfHOLExact value = shape ∧
                Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL s.structs
                  (shapeOfHOLExact value) ≤ 32
              by_cases hcond : condition
              · rw [ite_eq_left hcond] at hEval
                simp at hEval
              · rw [ite_eq_right hcond] at hEval
                simp at hEval
    case tick =>
      intro s t hEval
      rw [evaluateHOLFiniteState_tick] at hEval
      by_cases hc : s.clock = 0
      · simp only [ite_eq_left hc] at hEval
        have ht : t = emptyLocalsHOLFinite s := (Prod.mk.inj hEval).2.symm
        have hTree : timeoutTree .tick (bstHOL s) =
            ret (.inr (none, bstHOL s)) := by
          rw [timeoutTree, hProgMrec]
          simp [hProg, holMrec_simps_ret]
        rw [ht, hTree]
        have hTp : holTracePrefix (timeoutFs s)
            (ret (.inr (none, bstHOL s)) : HolPtree width) = lnil :=
          (holTracePrefixSimps (timeoutFs s)).1 (.inr (none, bstHOL s))
        rw [hTp, lappendHOL_nil_2nd]
        have hffi : (emptyLocalsHOLFinite s).ffi = s.ffi := rfl
        rw [hffi]
        exact lprefix_refl _
      · simp only [ite_eq_right hc] at hEval
        simp_all
    case annot =>
      intro v0 v1 s t hEval
      simp only [evaluateHOLFiniteState_annot] at hEval
      simp at hEval
    case call =>
      intro callType functionName arguments s ih t hEval
      rw [evaluateHOLFiniteState_call] at hEval
      simp only [evalListHOLFinite_eq_toExact] at hEval
      rw [evalList_bstate_classical s arguments] at hEval
      have hcodeB : (bstHOL s).code = s.code := rfl
      cases hargs : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width›
          (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e) with
      | none =>
          simp only [hargs] at hEval
          simp at hEval
      | some values =>
          simp only [hargs] at hEval
          cases hlook : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup
              functionName values with
          | none =>
              simp only [hlook] at hEval
              simp at hEval
          | some entry =>
              obtain ⟨body, newlocals, returnShape⟩ := entry
              simp only [hlook] at hEval
              by_cases hk : s.clock = 0
              · rw [ite_eq_left hk] at hEval
                have ht : t = emptyLocalsHOLFinite s := (Prod.mk.inj hEval).2.symm
                rw [ht]
                have hffi : (emptyLocalsHOLFinite s).ffi = s.ffi := rfl
                rw [hffi]
                exact (lprefix_append_iff _ _).mpr ⟨_, rfl⟩
              · rw [ite_eq_right hk] at hEval
                let sEntry : PanSemStateFiniteExact width σ :=
                  callEntryStateHOLFinite s newlocals
                cases hbody : evaluateHOLFiniteState sEntry body with
                | mk resBody postState =>
                    rw [hbody] at hEval
                    have hargsS : s.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (s.memaddrs a))
                        arguments = some values := by
                      rw [evalListHOLFinite_eq_toExact]
                      exact (evalList_bstate_classical s arguments).trans hargs
                    have hEntryFfi : sEntry.ffi = s.ffi := rfl
                    have hEntryBst : bstHOL sEntry =
                        { bstHOL s with locals := newlocals } := by
                      simpa only [sEntry] using bstHOL_callEntry s newlocals
                    have hBodyP0 := ih.2 values (body, newlocals, returnShape) body
                      (newlocals, returnShape) newlocals returnShape
                      ⟨hargsS, hlook, rfl, rfl, hk⟩
                    have hBodyP : TimeoutLPrefixP (width := width) (σ := σ)
                        (body, sEntry) := by
                      simpa only [sEntry, callEntryStateHOLFinite, decClockHOLFinite]
                        using hBodyP0
                    let K : PanItreePayload width → HolPtree width := fun a =>
                      holMrec hProgStep (hHandleCallRet callType returnShape (bstHOL s) a)
                    have hTreeEq : timeoutTree (.call callType functionName arguments)
                        (bstHOL s) =
                        tau (holBind
                          (timeoutTree body { bstHOL s with locals := newlocals }) K) := by
                      rw [timeoutTree,
                        @holMrecCall width ‹NeZero width› callType functionName arguments
                          (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hargs, lookupCodeCanonicalHOL, hcodeB, hlook]
                      rfl
                    cases resBody with
                    | none =>
                        simp at hEval
                    | some res =>
                        cases res with
                        | «break» =>
                            simp at hEval
                        | «continue» =>
                            simp at hEval
                        | error =>
                            simp at hEval
                        | finalFfi _ =>
                            simp at hEval
                        | timeOut =>
                            dsimp only at hEval
                            have ht : t = emptyLocalsHOLFinite postState :=
                              (Prod.mk.inj hEval).2.symm
                            have hHead := hBodyP postState hbody
                            have hHead' : lprefix (fromList t.ffi.ioEvents)
                                (lappendHOL (fromList s.ffi.ioEvents)
                                  (holTracePrefix (timeoutFs s)
                                    (timeoutTree body
                                      { bstHOL s with locals := newlocals }))) := by
                              rw [ht]
                              have hEmptyFfi : (emptyLocalsHOLFinite postState).ffi =
                                  postState.ffi := rfl
                              rw [hEmptyFfi]
                              simpa only [sEntry, timeoutFs, timeoutTree, hEntryFfi, hEntryBst]
                                using hHead
                            rw [hTreeEq]
                            exact liftTimeoutHead (fs := timeoutFs s)
                              (T := timeoutTree body
                                { bstHOL s with locals := newlocals })
                              (K := K) hHead'
                        | returned value =>
                            dsimp only at hEval
                            cases hs : shapeEqHOL (shapeOfHOLExact value) returnShape with
                            | false =>
                                simp only [hs, Bool.false_eq_true, ite_false] at hEval
                                simp at hEval
                            | true =>
                                simp only [hs, ite_true] at hEval
                                cases hc : callType with
                                | none =>
                                    simp only [hc] at hEval
                                    simp at hEval
                                | some inner =>
                                    rcases inner with ⟨kindOpt, handlerOpt⟩
                                    cases kindOpt with
                                    | none =>
                                        simp only [hc] at hEval
                                        simp at hEval
                                    | some binding =>
                                        rcases binding with ⟨kind, name⟩
                                        cases hv : isValidValueHOLExact s.toExact
                                            kind name value with
                                        | false =>
                                            simp only [hc, hv, Bool.false_eq_true,
                                              ite_false] at hEval
                                            simp at hEval
                                        | true =>
                                            simp only [hc, hv, ite_true] at hEval
                                            simp at hEval
                        | exception eid exn =>
                            dsimp only at hEval
                            cases hc : callType with
                            | none =>
                                simp only [hc] at hEval
                                simp at hEval
                            | some inner =>
                                rcases inner with ⟨kindOpt, handlerOpt⟩
                                cases handlerOpt with
                                | none =>
                                    simp only [hc] at hEval
                                    simp at hEval
                                | some handlerInfo =>
                                    rcases handlerInfo with
                                      ⟨handlerId, handlerVar, handlerProgram⟩
                                    simp only [hc] at hEval
                                    by_cases heq : eid = handlerId
                                    · rw [ite_eq_left heq] at hEval
                                      cases hsl : s.eshapes.lookup eid with
                                      | none =>
                                          simp only [hsl] at hEval
                                          simp at hEval
                                      | some shape =>
                                          simp only [hsl] at hEval
                                          by_cases hguard :
                                              (shapeEqHOL (shapeOfHOLExact exn) shape &&
                                                isValidValueHOLExact s.toExact .local
                                                  handlerVar exn) = true
                                          · rw [ite_eq_left hguard] at hEval
                                            have hguardProp := Bool.and_eq_true .. |>.mp hguard
                                            have hShapeEq : shapeOfHOLExact exn = shape :=
                                              (shapeEqHOL_eq_true _ _).mp hguardProp.1
                                            have hntBody :
                                                (some (.exception eid exn) :
                                                  Option (PanSemResultExact width)) ≠
                                                some .timeOut := by
                                              intro h
                                              injection h with h'
                                              cases h'
                                            have hbody' : evaluateHOLFiniteState sEntry body =
                                                (some (.exception eid exn), postState) := by
                                              simpa using hbody
                                            have hHandlerP := ih.1 values
                                              (body, newlocals, returnShape) body
                                              (newlocals, returnShape) newlocals returnShape
                                              (some (.exception eid exn), postState)
                                              (some (.exception eid exn)) postState
                                              (.exception eid exn) eid exn
                                              (kindOpt, some (handlerId, handlerVar,
                                                handlerProgram))
                                              kindOpt
                                              (some (handlerId, handlerVar, handlerProgram))
                                              (handlerId, (handlerVar, handlerProgram))
                                              handlerId (handlerVar, handlerProgram)
                                              handlerVar handlerProgram shape
                                              ⟨hargsS, hlook, rfl, rfl, hk,
                                                by simpa only [sEntry, callEntryStateHOLFinite,
                                                  decClockHOLFinite] using hbody'.symm,
                                                rfl, rfl, rfl, hc, rfl, rfl, rfl, rfl,
                                                heq, hsl, hShapeEq, hguardProp.2⟩
                                            obtain ⟨⟨nB, hLB⟩, hCompB, hTraceB⟩ :=
                                              evalForwardFacts body sEntry
                                                (some (.exception eid exn)) postState hbody' hntBody
                                            have hLB' : holLtree (γ := PanItreePayload width)
                                                (timeoutFs s)
                                                (timeoutTree body
                                                  { bstHOL s with locals := newlocals }) =
                                                (tau^[nB])
                                                  (ret (.inr (some (.exception eid exn),
                                                    bstHOL postState))) := by
                                              simpa only [sEntry, timeoutFs, timeoutTree,
                                                hEntryFfi, hEntryBst] using hLB
                                            have hCompB' : holCompFfi (timeoutFs s)
                                                (timeoutTree body
                                                  { bstHOL s with locals := newlocals }) =
                                                (ret (.inr (some (.exception eid exn),
                                                  bstHOL postState)), postState.ffi.ffiState) := by
                                              simpa only [sEntry, timeoutFs, timeoutTree,
                                                hEntryFfi, hEntryBst] using hCompB
                                            have hTraceB' : fromList postState.ffi.ioEvents =
                                                lappendHOL (fromList s.ffi.ioEvents)
                                                  (holTracePrefix (timeoutFs s)
                                                    (timeoutTree body
                                                      { bstHOL s with locals := newlocals })) := by
                                              simpa only [sEntry, timeoutFs, timeoutTree,
                                                hEntryFfi, hEntryBst] using hTraceB
                                            have hOraPost : postState.ffi.oracle =
                                                s.ffi.oracle := by
                                              have ho := evalOraclePreserved body sEntry
                                                (some (.exception eid exn)) postState hbody'
                                              simpa only [sEntry, hEntryFfi] using ho
                                            have hFsTpost :
                                                ((timeoutFs s).1, postState.ffi.ffiState) =
                                                timeoutFs postState := by
                                              simp [timeoutFs, hOraPost]
                                            have hTraceBind := holTracePrefix_bind_ret (k := K)
                                              hLB' hCompB'
                                            have hTraceBind' : holTracePrefix (timeoutFs s)
                                                (holBind (timeoutTree body
                                                  { bstHOL s with locals := newlocals }) K) =
                                                lappendHOL (holTracePrefix (timeoutFs s)
                                                  (timeoutTree body
                                                    { bstHOL s with locals := newlocals }))
                                                  (holTracePrefix (timeoutFs postState)
                                                    (K (.inr (some (.exception eid exn),
                                                      bstHOL postState)))) := by
                                              simpa only [hFsTpost] using hTraceBind
                                            let handlerState : PanSemStateFiniteExact width σ :=
                                              setVarHOLFinite handlerVar exn
                                                { postState with locals := s.locals }
                                            have hHandlerBst : bstHOL handlerState =
                                                setVarBState handlerVar exn
                                                  { bstHOL postState with
                                                    locals := (bstHOL s).locals } := by
                                              rw [show handlerState = _ from rfl]
                                              rw [bstHOL_setVar, bstHOL_setLocals]
                                              rfl
                                            have hHandlerFfi : handlerState.ffi = postState.ffi :=
                                              rfl
                                            have hValidEq : isValidValueHOLExact s.toExact .local
                                                handlerVar exn =
                                                isValidValueBState (bstHOL s) .local
                                                  handlerVar exn := by
                                              rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq]
                                              exact isValidValueBst s .local handlerVar exn
                                            have hsl' : (bstHOL s).eshapes.lookup handlerId =
                                                some shape := by
                                              simpa only [bstHOL_eshapes, ← heq] using hsl
                                            have hguardBST1 :
                                                shapeEqHOL (shapeOfHOLExact exn) shape = true :=
                                              hguardProp.1
                                            have hguardBST2 :
                                                isValidValueBState (bstHOL s) .local handlerVar
                                                  exn = true := by
                                              rw [← hValidEq]
                                              exact hguardProp.2
                                            let Kret : PanItreePayload width → HolPtree width :=
                                              fun a => holMrec hProgStep
                                                (ret (.inr (match a with
                                                  | .inl _ => (some .error, bstHOL postState)
                                                  | .inr answer' => answer')))
                                            have hKred : K (.inr (some (.exception eid exn),
                                                bstHOL postState)) =
                                                tau (holBind
                                                  (timeoutTree handlerProgram (bstHOL handlerState))
                                                  Kret) := by
                                              dsimp only [K]
                                              rw [holMrecHandleCallRetLemma callType returnShape
                                                (bstHOL s)
                                                (.inr (some (.exception eid exn),
                                                  bstHOL postState))]
                                              simp only [hc, heq, hsl', hguardBST1, hguardBST2,
                                                and_self, ite_true]
                                              rw [← hHandlerBst]
                                              rfl
                                            obtain ⟨Z, hZ⟩ := tracePrefix_bind_tau_decomp
                                              (fs := timeoutFs postState)
                                              (T := timeoutTree handlerProgram
                                                (bstHOL handlerState)) (K := Kret)
                                            have hKTrace : holTracePrefix (timeoutFs postState)
                                                (K (.inr (some (.exception eid exn),
                                                  bstHOL postState))) =
                                                lappendHOL (holTracePrefix (timeoutFs handlerState)
                                                  (timeoutTree handlerProgram
                                                    (bstHOL handlerState))) Z := by
                                              rw [hKred]
                                              simpa only [timeoutFs, hHandlerFfi] using hZ
                                            have hHandlerPrefix := hHandlerP t hEval
                                            have hTreeEq' : timeoutTree
                                                (.call (some (kindOpt, some (handlerId,
                                                  handlerVar, handlerProgram)))
                                                  functionName arguments) (bstHOL s) =
                                                tau (holBind
                                                  (timeoutTree body
                                                    { bstHOL s with locals := newlocals }) K) := by
                                              simpa only [hc] using hTreeEq
                                            rw [hTreeEq', holTracePrefixTau, hTraceBind',
                                              hKTrace]
                                            rw [← lappendHOL_assoc, ← hTraceB', ← hHandlerFfi]
                                            rw [← lappendHOL_assoc]
                                            exact lprefix_lappend_right Z hHandlerPrefix
                                          · rw [ite_eq_right hguard] at hEval
                                            simp at hEval
                                    · rw [ite_eq_right heq] at hEval
                                      simp at hEval
    case decCall =>
      intro resultVariable shape functionName arguments continuation s ih t hEval
      rw [evaluateHOLFiniteState_decCall_fixClockRewrite] at hEval
      simp only [evalListHOLFinite_eq_toExact] at hEval
      rw [evalList_bstate_classical s arguments] at hEval
      have hcodeB : (bstHOL s).code = s.code := rfl
      cases hargs : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width›
          (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e) with
      | none =>
          simp only [hargs] at hEval
          simp at hEval
      | some values =>
          simp only [hargs] at hEval
          cases hlook : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup
              functionName values with
          | none =>
              simp only [hlook] at hEval
              simp at hEval
          | some entry =>
              obtain ⟨body, newlocals, returnShape⟩ := entry
              simp only [hlook] at hEval
              by_cases hk : s.clock = 0
              · rw [ite_eq_left hk] at hEval
                have ht : t = emptyLocalsHOLFinite s := (Prod.mk.inj hEval).2.symm
                rw [ht]
                have hffi : (emptyLocalsHOLFinite s).ffi = s.ffi := rfl
                rw [hffi]
                exact (lprefix_append_iff _ _).mpr ⟨_, rfl⟩
              · rw [ite_eq_right hk] at hEval
                let sEntry : PanSemStateFiniteExact width σ :=
                  callEntryStateHOLFinite s newlocals
                cases hbody : evaluateHOLFiniteState sEntry body with
                | mk resBody postState =>
                    rw [hbody] at hEval
                    try dsimp only at hEval
                    have hargsS : s.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (s.memaddrs a))
                        arguments = some values := by
                      rw [evalListHOLFinite_eq_toExact]
                      exact (evalList_bstate_classical s arguments).trans hargs
                    have hEntryFfi : sEntry.ffi = s.ffi := rfl
                    have hEntryBst : bstHOL sEntry =
                        { bstHOL s with locals := newlocals } := by
                      simpa only [sEntry] using bstHOL_callEntry s newlocals
                    have hBodyP0 := ih.2 values (body, newlocals, returnShape) body
                      (newlocals, returnShape) newlocals returnShape
                      ⟨hargsS, hlook, rfl, rfl, hk⟩
                    have hBodyP : TimeoutLPrefixP (width := width) (σ := σ)
                        (body, sEntry) := by
                      simpa only [sEntry, callEntryStateHOLFinite, decClockHOLFinite]
                        using hBodyP0
                    let K : PanItreePayload width → HolPtree width := fun a =>
                      holMrec hProgStep
                        (hHandleDecCallRet resultVariable shape continuation
                          returnShape (bstHOL s) a)
                    have hTreeEq : timeoutTree
                        (.decCall resultVariable shape functionName arguments continuation)
                        (bstHOL s) =
                        tau (holBind
                          (timeoutTree body { bstHOL s with locals := newlocals }) K) := by
                      rw [timeoutTree,
                        @holMrecDecCall width ‹NeZero width› resultVariable shape
                          functionName arguments continuation (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hargs, lookupCodeCanonicalHOL, hcodeB, hlook]
                      rfl
                    cases resBody with
                    | none =>
                        simp at hEval
                    | some res =>
                        cases res with
                        | «break» =>
                            simp at hEval
                        | «continue» =>
                            simp at hEval
                        | error =>
                            simp at hEval
                        | finalFfi _ =>
                            simp at hEval
                        | exception _ _ =>
                            simp at hEval
                        | timeOut =>
                            dsimp only at hEval
                            have ht : t = emptyLocalsHOLFinite postState :=
                              (Prod.mk.inj hEval).2.symm
                            have hHead := hBodyP postState hbody
                            have hHead' : lprefix (fromList t.ffi.ioEvents)
                                (lappendHOL (fromList s.ffi.ioEvents)
                                  (holTracePrefix (timeoutFs s)
                                    (timeoutTree body
                                      { bstHOL s with locals := newlocals }))) := by
                              rw [ht]
                              have hEmptyFfi : (emptyLocalsHOLFinite postState).ffi =
                                  postState.ffi := rfl
                              rw [hEmptyFfi]
                              simpa only [sEntry, timeoutFs, timeoutTree, hEntryFfi,
                                hEntryBst] using hHead
                            rw [hTreeEq]
                            exact liftTimeoutHead (fs := timeoutFs s)
                              (T := timeoutTree body
                                { bstHOL s with locals := newlocals })
                              (K := K) hHead'
                        | returned retValue =>
                            dsimp only at hEval
                            by_cases hshape :
                                (shapeEqHOL (shapeOfHOLExact retValue) shape &&
                                  shapeEqHOL (shapeOfHOLExact retValue)
                                    returnShape) = true
                            · rw [ite_eq_left hshape] at hEval
                              try dsimp only at hEval
                              have hshapeProp := Bool.and_eq_true .. |>.mp hshape
                              have hShapeEq1 : shapeOfHOLExact retValue = shape :=
                                (shapeEqHOL_eq_true _ _).mp hshapeProp.1
                              have hShapeEq2 : shapeOfHOLExact retValue = returnShape :=
                                (shapeEqHOL_eq_true _ _).mp hshapeProp.2
                              let contState : PanSemStateFiniteExact width σ :=
                                setVarHOLFinite resultVariable retValue
                                  { postState with locals := s.locals }
                              cases hcont : evaluateHOLFiniteState contState continuation with
                              | mk resCont postCont =>
                                  rw [hcont] at hEval
                                  try dsimp only at hEval
                                  have hresCont : resCont = some .timeOut :=
                                    (Prod.mk.inj hEval).1
                                  have htEq : ({ postCont with
                                      locals := HolFiniteMapExact.resVarEq
                                        postCont.locals
                                        (resultVariable, s.locals.lookup resultVariable) } :
                                      PanSemStateFiniteExact width σ) = t :=
                                    (Prod.mk.inj hEval).2
                                  have hcontTO : evaluateHOLFiniteState contState
                                      continuation = (some .timeOut, postCont) := by
                                    rw [hcont, hresCont]
                                  have hntBody :
                                      (some (.returned retValue) :
                                        Option (PanSemResultExact width)) ≠
                                      some .timeOut := by
                                    intro h
                                    injection h with h'
                                    cases h'
                                  have hbody' : evaluateHOLFiniteState sEntry body =
                                      (some (.returned retValue), postState) := by
                                    simpa using hbody
                                  have hContP := ih.1 values
                                    (body, newlocals, returnShape) body
                                    (newlocals, returnShape) newlocals returnShape
                                    (some (.returned retValue), postState)
                                    (some (.returned retValue)) postState
                                    (.returned retValue) retValue
                                    ⟨hargsS, hlook, rfl, rfl, hk,
                                      by simpa only [sEntry, callEntryStateHOLFinite,
                                        decClockHOLFinite] using hbody'.symm,
                                      rfl, rfl, rfl, hShapeEq1, hShapeEq2⟩
                                  have hContPrefix := hContP postCont hcontTO
                                  obtain ⟨⟨nB, hLB⟩, hCompB, hTraceB⟩ :=
                                    evalForwardFacts body sEntry
                                      (some (.returned retValue)) postState hbody' hntBody
                                  have hLB' : holLtree (γ := PanItreePayload width)
                                      (timeoutFs s) (timeoutTree body
                                        { bstHOL s with locals := newlocals }) =
                                      (tau^[nB]) (ret (.inr (some (.returned retValue),
                                        bstHOL postState))) := by
                                    simpa only [sEntry, timeoutFs, timeoutTree,
                                      hEntryFfi, hEntryBst] using hLB
                                  have hCompB' : holCompFfi (timeoutFs s)
                                      (timeoutTree body
                                        { bstHOL s with locals := newlocals }) =
                                      (ret (.inr (some (.returned retValue),
                                        bstHOL postState)), postState.ffi.ffiState) := by
                                    simpa only [sEntry, timeoutFs, timeoutTree,
                                      hEntryFfi, hEntryBst] using hCompB
                                  have hTraceB' : fromList postState.ffi.ioEvents =
                                      lappendHOL (fromList s.ffi.ioEvents)
                                        (holTracePrefix (timeoutFs s)
                                          (timeoutTree body
                                            { bstHOL s with locals := newlocals })) := by
                                    simpa only [sEntry, timeoutFs, timeoutTree,
                                      hEntryFfi, hEntryBst] using hTraceB
                                  have hOraPost : postState.ffi.oracle = s.ffi.oracle := by
                                    have ho := evalOraclePreserved body sEntry
                                      (some (.returned retValue)) postState hbody'
                                    simpa only [sEntry, hEntryFfi] using ho
                                  have hFsTpost :
                                      ((timeoutFs s).1, postState.ffi.ffiState) =
                                      timeoutFs postState := by
                                    simp [timeoutFs, hOraPost]
                                  have hTraceBind := holTracePrefix_bind_ret (k := K)
                                    hLB' hCompB'
                                  have hTraceBind' : holTracePrefix (timeoutFs s)
                                      (holBind (timeoutTree body
                                        { bstHOL s with locals := newlocals }) K) =
                                      lappendHOL (holTracePrefix (timeoutFs s)
                                        (timeoutTree body
                                          { bstHOL s with locals := newlocals }))
                                        (holTracePrefix (timeoutFs postState)
                                          (K (.inr (some (.returned retValue),
                                            bstHOL postState)))) := by
                                    simpa only [hFsTpost] using hTraceBind
                                  have hContBst : bstHOL contState =
                                      setVarBState resultVariable retValue
                                        { bstHOL postState with
                                          locals := (bstHOL s).locals } := by
                                    rw [show contState = _ from rfl]
                                    rw [bstHOL_setVar, bstHOL_setLocals]
                                    rfl
                                  have hContFfi : contState.ffi = postState.ffi := rfl
                                  let Kret : PanItreePayload width → HolPtree width :=
                                    fun a => holMrec hProgStep
                                      (ret (.inr (match a with
                                        | .inl _ => (some .error, bstHOL postState)
                                        | .inr (result, state'') =>
                                            (result, { state'' with
                                              locals :=
                                                PanSemStateFiniteExact.resVarHOLFinite
                                                  state''.locals
                                                  (resultVariable,
                                                    (bstHOL s).locals.lookup
                                                      resultVariable) }))))
                                  have hKred : K (.inr (some (.returned retValue),
                                      bstHOL postState)) =
                                      tau (holBind
                                        (timeoutTree continuation (bstHOL contState)) Kret) := by
                                    dsimp only [K]
                                    rw [holMrecHandleDecCallRetLemma resultVariable shape
                                      continuation returnShape (bstHOL s)
                                      (.inr (some (.returned retValue),
                                        bstHOL postState))]
                                    simp only [hshapeProp.1, hshapeProp.2, and_self,
                                      ite_true]
                                    rw [← hContBst]
                                    rfl
                                  obtain ⟨Z, hZ⟩ := tracePrefix_bind_tau_decomp
                                    (fs := timeoutFs postState)
                                    (T := timeoutTree continuation (bstHOL contState))
                                    (K := Kret)
                                  have hKTrace : holTracePrefix (timeoutFs postState)
                                      (K (.inr (some (.returned retValue),
                                        bstHOL postState))) =
                                      lappendHOL (holTracePrefix (timeoutFs contState)
                                        (timeoutTree continuation (bstHOL contState))) Z := by
                                    rw [hKred]
                                    simpa only [timeoutFs, hContFfi] using hZ
                                  have htFfi : t.ffi = postCont.ffi := by
                                    rw [← htEq]
                                  have hContPrefix' : lprefix (fromList t.ffi.ioEvents)
                                      (lappendHOL (fromList contState.ffi.ioEvents)
                                        (holTracePrefix (timeoutFs contState)
                                          (timeoutTree continuation (bstHOL contState)))) := by
                                    rw [htFfi]
                                    simpa only [timeoutFs, timeoutTree] using hContPrefix
                                  have hTreeEq' : timeoutTree
                                      (.decCall resultVariable shape functionName
                                        arguments continuation) (bstHOL s) =
                                      tau (holBind (timeoutTree body
                                        { bstHOL s with locals := newlocals }) K) := hTreeEq
                                  rw [hTreeEq', holTracePrefixTau, hTraceBind', hKTrace]
                                  rw [← lappendHOL_assoc, ← hTraceB', ← hContFfi]
                                  rw [← lappendHOL_assoc]
                                  exact lprefix_lappend_right Z hContPrefix'
                            · rw [ite_eq_right hshape] at hEval
                              simp at hEval
    case ext =>
      intro ffi_index ptr1 len1 ptr2 len2 s t hEval
      rw [evaluateHOLFiniteState_extCall_source] at hEval
      simp only [evalHOLFinite_eq_toExact, evalExact_bstate_classical] at hEval
      cases h1 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) ptr1 with
      | none =>
          simp only [h1] at hEval
          simp at hEval
      | some v1 =>
          simp only [h1] at hEval
          cases v1 with
          | rStruct _ =>
              simp at hEval
          | nStruct _ _ =>
              simp at hEval
          | val p1 =>
              cases p1 with
              | word address1 =>
                  cases h2 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) len1 with
                  | none =>
                      simp only [h2] at hEval
                      simp at hEval
                  | some v2 =>
                      simp only [h2] at hEval
                      cases v2 with
                      | rStruct _ =>
                          simp at hEval
                      | nStruct _ _ =>
                          simp at hEval
                      | val p2 =>
                          cases p2 with
                          | word length1 =>
                              cases h3 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                                  ptr2 with
                              | none =>
                                  simp only [h3] at hEval
                                  simp at hEval
                              | some v3 =>
                                  simp only [h3] at hEval
                                  cases v3 with
                                  | rStruct _ =>
                                      simp at hEval
                                  | nStruct _ _ =>
                                      simp at hEval
                                  | val p3 =>
                                      cases p3 with
                                      | word address2 =>
                                          cases h4 : @evalBStateHOLFinite width ‹NeZero width›
                                              (bstHOL s)
                                              (fun a => Classical.propDecidable
                                                ((bstHOL s).memaddrs a)) len2 with
                                          | none =>
                                              simp only [h4] at hEval
                                              simp at hEval
                                          | some v4 =>
                                              simp only [h4] at hEval
                                              cases v4 with
                                              | rStruct _ =>
                                                  simp at hEval
                                              | nStruct _ _ =>
                                                  simp at hEval
                                              | val p4 =>
                                                  cases p4 with
                                                  | word length2 =>
                                                      cases hr1 : readBytearrayWordHOL
                                                          (byteWidth := 8) address1
                                                          length1.toNat
                                                          (@panMemLoadByteWord8HOL width
                                                            ‹NeZero width› s.memory s.memaddrs
                                                            (fun a =>
                                                              Classical.propDecidable
                                                                (s.memaddrs a)) s.be) with
                                                      | none =>
                                                          simp only [hr1] at hEval
                                                          simp at hEval
                                                      | some bytes1 =>
                                                          cases hr2 : readBytearrayWordHOL
                                                              (byteWidth := 8) address2
                                                              length2.toNat
                                                              (@panMemLoadByteWord8HOL width
                                                                ‹NeZero width› s.memory
                                                                s.memaddrs
                                                                (fun a =>
                                                                  Classical.propDecidable
                                                                    (s.memaddrs a)) s.be) with
                                                          | none =>
                                                              simp only [hr1, hr2] at hEval
                                                              simp at hEval
                                                          | some bytes2 =>
                                                              cases hcall : callFFIHOL s.ffi
                                                                  (.extCall ffi_index)
                                                                  bytes1 bytes2 with
                                                              | final event =>
                                                                  simp only [hr1, hr2,
                                                                    hcall] at hEval
                                                                  simp at hEval
                                                              | ret newFfi newBytes =>
                                                                  simp only [hr1, hr2,
                                                                    hcall] at hEval
                                                                  simp at hEval
  exact hAll p s t hEval

/-- HOL `timeout_div_LPREFIX` (`pan_itreeEquivProofScript.sml:950`): when the
    functional evaluation times out and the interaction-tree semantics diverges,
    the timeout run's FFI event list is a prefix of the initial event list
    followed by the tree trace.  Proof-length note: HOL's proof is about 220
    lines using its `eval` automation; the Lean proof is about 7x that length
    because every `ProgHOL` constructor, timeout arm and trace decomposition is
    explicit.  No premise or case is omitted. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml"
  "timeout_div_LPREFIX" 950 (words_as_type_indexed_bitvec)]
theorem holTimeoutDivLPREFIX {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (t : PanSemStateFiniteExact width σ)
    (h : evaluateHOLFiniteState s p = (some .timeOut, t) ∧
      holDiv (s.ffi.oracle, s.ffi.ffiState)
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))) :
    lprefix (fromList t.ffi.ioEvents)
      (lappendHOL (fromList s.ffi.ioEvents)
        (holTracePrefix (s.ffi.oracle, s.ffi.ffiState)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)))) := by
  exact timeoutLPrefixOfEval p s t h.1

end Flapjack
