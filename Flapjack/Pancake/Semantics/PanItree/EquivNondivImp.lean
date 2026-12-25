module

public import Flapjack.Pancake.Semantics.PanItree.EquivVis
public import Flapjack.Pancake.Semantics.PanItree.EquivNondivEval

@[expose] public section

/-!
# `pan_itreeEquivProof`: a finite `ltree` run yields a clocked evaluation

HOL `pan_itreeEquivProofScript.sml:512` `nondiv_imp_evaluate` and its
FFI-pair variant `nondiv_imp_evaluate'` (`:776`).
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.Basis.Pure.MlString
open PanSemStateFiniteExact

private theorem extHOL_bst_withClock {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (k : Nat) :
    extHOL (bstHOL s) k s.ffi = { s with clock := k } := by
  cases s
  rfl

private theorem ltreeRetTreeEq {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (t : HolPtree width) (r : PanItreePayload width)
    (h : holLtree (γ := PanItreePayload width) fs t = ret r) : t = ret r := by
  rcases itree_cases t with ⟨r', rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
  · rw [holLtreeRet] at h
    exact congrArg ret ((holRetInjEq).mp h)
  · rw [holLtreeTau] at h
    exact absurd h.symm (holRetNeTau r _)
  · obtain ⟨name, conf, ws⟩ := e
    rw [holLtreeVis] at h
    cases hstep : fs.1 name fs.2 conf ws with
    | ret fs' ws' =>
        simp only [hstep] at h
        split_ifs at h
        all_goals exact absurd h.symm (holRetNeTau r _)
    | final outcome =>
        simp only [hstep] at h
        exact absurd h.symm (holRetNeTau r _)

private theorem evalOfTreeRet {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (p : ProgHOL width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (hTree : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      p (bstHOL s) = ret (.inr (res, t))) :
    ∃ (k : Nat) (t' : PanSemStateFiniteExact width σ),
      evaluateHOLFiniteState { s with clock := k } p = (res, t') ∧
      bstHOL t' = t ∧ res ≠ some .timeOut := by
  have h0 : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      p (bstHOL s) = (tau^[0]) (ret (.inr (res, t))) := by
    simpa only [Function.iterate_zero_apply] using hTree
  obtain ⟨k, k', hAll, -, hne, -⟩ :=
    holMrecFunpowRetEvaluate p (bstHOL s) 0 res t h0
  refine ⟨k, extHOL t k' s.ffi, ?_, ?_, hne⟩
  · have hAt := hAll s.ffi
    rw [extHOL_bst_withClock] at hAt
    exact hAt
  · rfl


private theorem ltreeRetEqPayload {width : Nat} {σ γ : Type} [NeZero width]
    (fs : HolFst σ) {r r' : PanItreePayload width} {n : Nat}
    (h : holLtree (γ := γ) fs (ret r : HolPtree width) = (tau^[n]) (ret r')) :
    r = r' := by
  rw [holLtreeRet] at h
  exact tauIterRetEq (a := 0) (b := n) (by simpa using h)

private theorem ltreeTauBindSplit {width : Nat} {σ : Type} [NeZero width]
    [Nonempty σ] {fs : HolFst σ} {T : HolPtree width}
    {K : PanItreePayload width → HolPtree width} {m : Nat}
    {r : PanItreePayload width}
    (h : holLtree (γ := PanItreePayload width) fs (tau (holBind T K)) =
      tau ((tau^[m]) (ret r))) :
    ∃ (n' : Nat) (r' : PanItreePayload width) (n'' : Nat),
      holLtree (γ := PanItreePayload width) fs T = (tau^[n']) (ret r') ∧
      holLtree (γ := PanItreePayload width) (fs.1, (holCompFfi fs T).2) (K r') =
        (tau^[n'']) (ret r) ∧ n' + n'' = m := by
  rw [holLtreeTau] at h
  exact ltreeBindSplit (tau_inj_eq h)



private theorem evalGuardAtClock {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (k : Nat) (guard : ExpHOL width)
    (v : ValueHOL width) [hdec : DecidablePred (bstHOL s).memaddrs]
    (h : @evalBStateHOLFinite width _ (bstHOL s) hdec guard = some v) :
    @PanSemStateFiniteExact.evalHOLFinite width σ _ ({ s with clock := k } :
        PanSemStateFiniteExact width σ)
      (fun address => Classical.propDecidable
        (({ s with clock := k } : PanSemStateFiniteExact width σ).memaddrs address)) guard =
      some v := by
  classical
  unfold PanSemStateFiniteExact.evalHOLFinite
  rw [evalExact_bstate_classical]
  have hclass := @evalBStateHOLFinite_classical width _ (bstHOL s) hdec guard
  have hc : @evalBStateHOLFinite width _ (bstHOL s)
      (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) guard =
      some v := by
    rw [hclass] at h
    exact h
  rw [bstHOL_setClock]
  exact hc


private theorem evaluateWhileStep {width : Nat} {σ : Type} [NeZero width]
    (guard : ExpHOL width) (body : ProgHOL width)
    (s : PanSemStateFiniteExact width σ) (k1 : Nat) (bits : BitVec width)
    (hz : bits ≠ 0) [hdec : DecidablePred (bstHOL s).memaddrs]
    (hg : @evalBStateHOLFinite width _ (bstHOL s) hdec guard =
      some (.val (.word bits))) :
    evaluateHOLFiniteState { s with clock := k1 + 1 } (.while guard body) =
      (let bodyOutput := evaluateHOLFiniteState { s with clock := k1 } body
       match bodyOutput.1 with
       | none => evaluateHOLFiniteState bodyOutput.2 (.while guard body)
       | some .continue => evaluateHOLFiniteState bodyOutput.2 (.while guard body)
       | some .break => (none, bodyOutput.2)
       | some result => (some result, bodyOutput.2)) := by
  classical
  rw [evaluateHOLFiniteState_while_fixClockRewrite]
  have hg' := evalGuardAtClock s (k1 + 1) guard (.val (.word bits)) hg
  simp only [hg', ite_eq_left hz]
  have hclock : (k1 + 1 : Nat) ≠ 0 := by omega
  simp only [ite_eq_right hclock]
  have hck : k1 + 1 - 1 = k1 := by omega
  have hdecClock : decClockHOLFinite
      ({ s with clock := k1 + 1 } : PanSemStateFiniteExact width σ) =
      { s with clock := k1 } := by
    cases s
    simp only [decClockHOLFinite, hck]
  rw [hdecClock]
  rfl



private theorem evalCallStep {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (info : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
    (function : MlS) (arguments : List (ExpHOL width))
    (args : List (ValueHOL width)) (body : ProgHOL width)
    (callee : HolFiniteMapExact MlS (ValueHOL width)) (returnShape : ShapeHOL)
    (resCal : Option (PanSemResultExact width))
    (u1 : PanSemStateFiniteExact width σ)
    (hArgs : state.evalListHOLFinite
      (h := fun a => Classical.propDecidable (state.memaddrs a)) arguments = some args)
    (hLook : PanSemStateFiniteExact.lookupCodeHOLFinite (state.code.lookup)
      function args = some (body, callee, returnShape))
    (hClock : state.clock ≠ 0)
    (hEval : evaluateHOLFiniteState (callEntryStateHOLFinite state callee) body =
      (resCal, u1)) :
    evaluateHOLFiniteState state (.call info function arguments) =
      (match resCal with
       | none => (some .error, u1)
       | some .break => (some .error, u1)
       | some .continue => (some .error, u1)
       | some (.returned value) =>
           if shapeEqHOL (shapeOfHOLExact value) returnShape then
             (match info with
              | none => (some (.returned value), emptyLocalsHOLFinite u1)
              | some (none, _) => (none, { u1 with locals := state.locals })
              | some (some (kind, name), _) =>
                  if isValidValueHOLExact state.toExact kind name value then
                    (none, setKvarHOLFinite kind name value { u1 with locals := state.locals })
                  else (some .error, u1))
           else (some .error, u1)
       | some (.exception exceptionId value) =>
           (match info with
            | none => (some (.exception exceptionId value), emptyLocalsHOLFinite u1)
            | some (_, none) =>
                (some (.exception exceptionId value), emptyLocalsHOLFinite u1)
            | some (_, some (handlerId, handlerVar, handlerProgram)) =>
                if exceptionId = handlerId then
                  (match state.eshapes.lookup exceptionId with
                   | some shape =>
                       if shapeEqHOL (shapeOfHOLExact value) shape &&
                           isValidValueHOLExact state.toExact .local handlerVar value then
                         evaluateHOLFiniteState
                           (setVarHOLFinite handlerVar value { u1 with locals := state.locals })
                           handlerProgram
                       else (some .error, u1)
                   | none => (some .error, u1))
                else (some (.exception exceptionId value), emptyLocalsHOLFinite u1))
       | some other => (some other, emptyLocalsHOLFinite u1)) := by
  classical
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hLook]
  dsimp only
  rw [ite_eq_right hClock]
  conv_lhs => rw [hEval]
  cases resCal with
  | none => rfl
  | some r =>
      cases r
      all_goals rfl

private theorem evalDecCallStep {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (resultName : MlS) (shape : ShapeHOL) (function : MlS)
    (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
    (args : List (ValueHOL width)) (body : ProgHOL width)
    (callee : HolFiniteMapExact MlS (ValueHOL width)) (returnShape : ShapeHOL)
    (resCal : Option (PanSemResultExact width))
    (u1 : PanSemStateFiniteExact width σ)
    (hArgs : state.evalListHOLFinite
      (h := fun a => Classical.propDecidable (state.memaddrs a)) arguments = some args)
    (hLook : PanSemStateFiniteExact.lookupCodeHOLFinite (state.code.lookup)
      function args = some (body, callee, returnShape))
    (hClock : state.clock ≠ 0)
    (hEval : evaluateHOLFiniteState (callEntryStateHOLFinite state callee) body =
      (resCal, u1)) :
    evaluateHOLFiniteState state (.decCall resultName shape function arguments continuation) =
      (match resCal with
       | none => (some .error, u1)
       | some .break => (some .error, u1)
       | some .continue => (some .error, u1)
       | some (.returned value) =>
           if shapeEqHOL (shapeOfHOLExact value) shape &&
               shapeEqHOL (shapeOfHOLExact value) returnShape then
             let continuationState :=
               setVarHOLFinite resultName value { u1 with locals := state.locals }
             let continuationOutput :=
               evaluateHOLFiniteState continuationState continuation
             (continuationOutput.1,
               { continuationOutput.2 with
                 locals := HolFiniteMapExact.resVarEq continuationOutput.2.locals
                   (resultName, state.locals.lookup resultName) })
           else (some .error, u1)
       | some other => (some other, emptyLocalsHOLFinite u1)) := by
  classical
  rw [evaluateHOLFiniteState_eq_evaluate_def]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hLook]
  dsimp only
  rw [ite_eq_right hClock]
  conv_lhs => rw [hEval]
  cases resCal with
  | none => rfl
  | some r =>
      cases r
      all_goals rfl

private theorem evalAtClock2 {width : Nat} {σ : Type} [NeZero width]
    (p1 p2 : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (res1 : Option (PanSemResultExact width)) (u1 : PanSemStateFiniteExact width σ)
    (k1 : Nat) (res2 : Option (PanSemResultExact width))
    (u2 : PanSemStateFiniteExact width σ) (k2 : Nat)
    (h1 : evaluateHOLFiniteState { s with clock := k1 } p1 = (res1, u1) ∧
      res1 ≠ some .timeOut)
    (h2 : evaluateHOLFiniteState { u1 with clock := k2 } p2 = (res2, u2) ∧
      res2 ≠ some .timeOut) :
    ∃ C : Nat,
      evaluateHOLFiniteState { s with clock := k1 + C } p1 =
        (res1, { u1 with clock := u1.clock + C }) ∧
      evaluateHOLFiniteState { u1 with clock := u1.clock + C } p2 =
        (res2, { u2 with clock := u2.clock + (u1.clock + C - k2) }) := by
  let C : Nat := max 0 (k2 - u1.clock)
  refine ⟨C, ?_, ?_⟩
  · have hsh := evalAddClockEq p1 { s with clock := k1 } res1 u1 C h1
    simpa only [Nat.add_sub_cancel_left] using hsh
  · have hC : k2 - u1.clock ≤ C := le_max_right _ _
    have hk2D : k2 + (u1.clock + C - k2) = u1.clock + C := by omega
    have hsh := evalAddClockEq p2 { u1 with clock := k2 } res2 u2
      (u1.clock + C - k2) h2
    rw [hk2D] at hsh
    exact hsh

private theorem evalListBaseClassical {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (arguments : List (ExpHOL width))
    (args : List (ValueHOL width))
    (h : arguments.mapM (fun e => @evalBStateHOLFinite width _ (bstHOL s)
      (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e) =
      some args) :
    s.evalListHOLFinite
      (h := fun address => Classical.propDecidable (s.memaddrs address)) arguments =
      some args := by
  rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact]
  exact (evalList_bstate_classical s arguments).trans h

private theorem evalListShift {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (k : Nat) (arguments : List (ExpHOL width))
    (args : List (ValueHOL width))
    (hArgs : s.evalListHOLFinite
      (h := fun a => Classical.propDecidable (s.memaddrs a)) arguments = some args) :
    ({ s with clock := k } : PanSemStateFiniteExact width σ).evalListHOLFinite
      (h := fun a => Classical.propDecidable
        (({ s with clock := k } : PanSemStateFiniteExact width σ).memaddrs a))
      arguments = some args := by
  have hUpd := Flapjack.EvaluateClockSubCall.evalList_upd_clock s k arguments
  exact hUpd.trans hArgs


private theorem evalAtClock {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (st : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width))
    (st1 : PanSemStateFiniteExact width σ)
    (h : evaluateHOLFiniteState st p = (res, st1) ∧ res ≠ some .timeOut)
    (target : Nat) (hle : st.clock ≤ target) :
    evaluateHOLFiniteState { st with clock := target } p =
      (res, { st1 with clock := st1.clock + (target - st.clock) }) := by
  have hck := evalAddClockEq p st res st1 (target - st.clock) h
  have hclock : st.clock + (target - st.clock) = target := by omega
  rw [hclock] at hck
  exact hck

private theorem evalFstEndpoint {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (n : Nat) (r : Option (PanSemResultExact width) × PanBStateFiniteExact width)
    (k : Nat) (res : Option (PanSemResultExact width))
    (t : PanSemStateFiniteExact width σ)
    (hL : holLtree (γ := PanItreePayload width) fs
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
      (tau^[n]) (ret (.inr r)))
    (hEval : evaluateHOLFiniteState { s with clock := k } p = (res, t))
    (hnt : res ≠ some .timeOut)
    (hfs : fs = (s.ffi.oracle, s.ffi.ffiState)) :
    (t.ffi.oracle, t.ffi.ffiState) =
      (fs.1, (holCompFfi fs
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))).2) := by
  have h1 : fs.1 = s.ffi.oracle := congrArg Prod.fst hfs
  have h2 : fs.2 = s.ffi.ffiState := congrArg Prod.snd hfs
  obtain ⟨-, -, hcomp⟩ := holNondivEvaluate' fs p s n r k res t
    ⟨hL, hEval, hnt, h1, h2⟩
  have hor := evalOraclePreserved p { s with clock := k } res t hEval
  have hnon : (⟨fs.2⟩ : Nonempty σ) = ‹Nonempty σ› := Subsingleton.elim _ _
  have hcomp' : t.ffi.ffiState = (holCompFfi fs
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s))).2 := by
    simpa only [hnon] using hcomp
  refine Prod.ext ?_ hcomp'
  rw [hor]
  exact h1.symm


private theorem panWordToBytesHOL_eq_holByte {width : Nat} [NeZero width]
    (value : RiscV.Word width) :
    panWordToBytesHOL value false = HolByte.wordToBytes value false := by
  rw [Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenCorrect.panWordToBytes_eq_shared,
    Flapjack.Compiler.Backend.LabToTarget.sharedMemoryWordBytes_eq]

private theorem panWordOfBytesHOL_eq_holByte {width : Nat} [NeZero width]
    (bigEndian : Bool) (address : RiscV.Word width) (bytes : List (BitVec 8)) :
    panWordOfBytesHOL bigEndian address bytes =
      HolByte.wordOfBytes bigEndian address bytes := by
  rw [Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenCorrect.panWordOfBytes_eq_wordOfBytesHOL8,
    Flapjack.Compiler.Backend.LabToTarget.wordOfBytesHOL8_eq]

private theorem payloadOfVisCont {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (payload : PanItreePayload width) (m : Nat)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : holLtree (γ := PanItreePayload width) fs (tau (ret payload)) =
      (tau^[m]) (ret (.inr (res, t)))) :
    payload = .inr (res, t) := by
  rw [holLtreeTau, holLtreeRet] at h
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact absurd h (holRetNeTau _ _).symm
  | succ k =>
      rw [Function.iterate_succ_apply'] at h
      have h1 := tau_inj_eq h
      exact tauIterRetEq (a := 0) (b := k) (by simpa using h1)


private theorem ofExact_update_memory_ffi_any {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (memory : RiscV.Word width → HolWordLab width) (ffi : HolFfiState σ)
    (support : ({ state.toExact with memory := memory, ffi := ffi } :
      PanSemStateExact width σ).FiniteSupport) :
    PanSemStateFiniteExact.ofExact { state.toExact with memory := memory, ffi := ffi }
        support = { state with memory := memory, ffi := ffi } := by
  cases state
  rfl

private theorem bstHOL_setMemoryFfi {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (m : RiscV.Word width → HolWordLab width) (ffi : HolFfiState σ) :
    bstHOL ({ s with memory := m, ffi := ffi } :
        PanSemStateFiniteExact width σ) =
      { bstHOL s with memory := m } := rfl

private theorem ltreeRetNeSucc {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (r r' : PanItreePayload width) (m : Nat)
    (h : holLtree (γ := PanItreePayload width) fs (ret r : HolPtree width) =
      tau ((tau^[m]) (ret r'))) : False := by
  rw [holLtreeRet] at h
  exact holRetNeTau r ((tau^[m]) (ret r')) h

/-- HOL `nondiv_imp_evaluate` (`pan_itreeEquivProofScript.sml:512`): a finite
    `Tau`-to-`Ret` run of the interaction-tree semantics produces a clocked
    non-timeout evaluation.

    The Lean proof is about 10x HOL's 264 lines because every `ProgHOL`
    constructor arm and its guard/oracle case split is explicit, whereas HOL's
    `fs`/`gvs` automation hides them; no arm or premise is omitted. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_imp_evaluate" 512
  (words_as_type_indexed_bitvec)]
theorem holNondivImpEvaluate {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (p : ProgHOL width) (n : Nat)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : holLtree (γ := PanItreePayload width) (s.ffi.oracle, s.ffi.ffiState)
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
      (tau^[n]) (ret (.inr (res, t)))) :
    ∃ (k : Nat) (t' : PanSemStateFiniteExact width σ),
      evaluateHOLFiniteState { s with clock := k } p = (res, t') ∧
      bstHOL t' = t ∧ res ≠ some .timeOut := by
  classical
  have : Nonempty σ := ⟨s.ffi.ffiState⟩
  let fs : HolFst σ := (s.ffi.oracle, s.ffi.ffiState)
  induction n using Nat.strongRecOn generalizing p s res t with
  | ind n ih =>
    cases n with
    | zero =>
        rw [Function.iterate_zero_apply] at h
        have ht : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            p (bstHOL s) = ret (.inr (res, t)) :=
          ltreeRetTreeEq fs _ _ h
        exact evalOfTreeRet s p res t ht
    | succ m =>
        rw [Function.iterate_succ_apply'] at h
        cases p with
        | skip =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8))
              (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8))
              (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              (bstHOL s) (MlString.implode []) (MlString.implode [])).1] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | annot tag text =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8))
              (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8))
              (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              (bstHOL s) tag text).2.2.2.1] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | «break» =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8))
              (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8))
              (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              (bstHOL s) (MlString.implode []) (MlString.implode [])).2.1] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | «continue» =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8))
              (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8))
              (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              (bstHOL s) (MlString.implode []) (MlString.implode [])).2.2.2.2] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | tick =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8))
              (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8))
              (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              (bstHOL s) (MlString.implode []) (MlString.implode [])).2.2.1] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | «return» value =>
            rw [holMrecReturn (β := HolFfiOutcome ⊕ List (BitVec 8))
              value (bstHOL s)] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | raise exceptionId value =>
            rw [holMrecRaise (β := HolFfiOutcome ⊕ List (BitVec 8))
              exceptionId value (bstHOL s)] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | assign kind name value =>
            rw [holMrecAssign (β := HolFfiOutcome ⊕ List (BitVec 8))
              kind name value (bstHOL s)] at h
            repeat (split at h)
            all_goals exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | primitive name operation arguments =>
            rw [holMrecPrimitive (β := HolFfiOutcome ⊕ List (BitVec 8))
              name operation arguments (bstHOL s)] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | store destination source =>
            rw [holMrecStore (β := HolFfiOutcome ⊕ List (BitVec 8))
              destination source (bstHOL s)] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | store32 destination source =>
            rw [holMrecStore32 (β := HolFfiOutcome ⊕ List (BitVec 8))
              destination source (bstHOL s)] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | storeByte destination source =>
            rw [holMrecStoreByte (β := HolFfiOutcome ⊕ List (BitVec 8))
              destination source (bstHOL s)] at h
            exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | dec name shape initializer body =>
            rw [holMrecDec name shape initializer body (bstHOL s)] at h
            cases hi : evalBStateHOLFinite (bstHOL s) initializer with
            | none =>
                simp only [hi] at h
                exact False.elim (ltreeRetNeSucc fs _ _ m h)
            | some value =>
                simp only [hi] at h
                by_cases hs : shapeEqHOL (shapeOfHOLExact value) shape = true
                · rw [ite_eq_left hs] at h
                  obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                    ltreeTauBindSplit (fs := fs)
                      (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                        body (setVarBState name value (bstHOL s)))
                      (K := fun a => ret (.inr (match a with
                        | .inl _ => (some .error, bstHOL s)
                        | .inr (result, state') =>
                            (result, { state' with
                              locals := resVarHOLFinite state'.locals
                                (name, (bstHOL s).locals.lookup name) })))) h
                  obtain ⟨y, hy⟩ := holNondivINR fs body
                    (setVarBState name value (bstHOL s)) n' r' hT
                  rw [hy] at hT hK
                  rcases y with ⟨res1, tb1⟩
                  let sb := setVarHOLFinite name value s
                  have hsb : bstHOL sb = setVarBState name value (bstHOL s) :=
                    bstHOL_setVar name value s
                  have hfsb : (sb.ffi.oracle, sb.ffi.ffiState) = fs := rfl
                  have hT' : holLtree (γ := PanItreePayload width)
                      (sb.ffi.oracle, sb.ffi.ffiState)
                      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                        body (bstHOL sb)) =
                      (tau^[n']) (ret (.inr (res1, tb1))) := by
                    rw [hsb, hfsb]
                    exact hT
                  have hlt : n' < m + 1 := by omega
                  obtain ⟨k1, u1, hEval1, hbst1, hnt1⟩ :=
                    ih n' hlt sb body res1 tb1 hT'
                  have hK' : holLtree (γ := PanItreePayload width)
                      (fs.1, (holCompFfi fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                        body (setVarBState name value (bstHOL s)))).2)
                      (ret (.inr ((res1, { tb1 with
                        locals := resVarHOLFinite tb1.locals
                          (name, (bstHOL s).locals.lookup name) }) :
                        Option (PanSemResultExact width) ×
                          PanBStateFiniteExact width))) =
                      (tau^[n'']) (ret (.inr (res, t))) := by
                    have hk := hK
                    dsimp only at hk
                    exact hk
                  have hpay : res1 = res ∧
                      ({ tb1 with
                        locals := resVarHOLFinite tb1.locals
                          (name, (bstHOL s).locals.lookup name) } :
                        PanBStateFiniteExact width) = t := by
                    have hpair : ((res1, { tb1 with
                        locals := resVarHOLFinite tb1.locals
                          (name, (bstHOL s).locals.lookup name) }) :
                          Option (PanSemResultExact width) ×
                            PanBStateFiniteExact width) = (res, t) := by
                      have hinj := ltreeRetEqPayload fs hK'
                      cases hinj
                      rfl
                    exact Prod.mk.inj hpair
                  obtain ⟨hres1, ht1⟩ := hpay
                  rw [← hres1]
                  refine ⟨k1, { u1 with
                    locals := HolFiniteMapExact.resVarEq u1.locals
                      (name, ({ s with clock := k1 } :
                        PanSemStateFiniteExact width σ).locals.lookup name) },
                    ?_, ?_, hnt1⟩
                  · rw [evaluateHOLFiniteState_dec_total]
                    have hinit : @evalHOLExact width σ _ ({ s with clock := k1 } :
                        PanSemStateFiniteExact width σ).toExact
                        (fun address => Classical.propDecidable
                          (({ s with clock := k1 } : PanSemStateFiniteExact width σ).memaddrs
                            address)) initializer = some value := by
                      rw [evalExact_bstate_classical]
                      have hi_class : @evalBStateHOLFinite width _
                          (bstHOL s)
                          (fun address => Classical.propDecidable
                            ((bstHOL s).memaddrs address)) initializer = some value := by
                        rw [← evalBStateHOLFinite_classical]
                        exact hi
                      simp only [bstHOL_setClock]
                      exact hi_class
                    have hshape : shapeEqHOL shape (shapeOfHOLExact value) = true := by
                      rw [shapeEqHOL_comm']
                      exact hs
                    simp only [hinit, hshape, ite_true]
                    have hbstateq : setVarHOLFinite name value
                        ({ s with clock := k1 } : PanSemStateFiniteExact width σ) =
                        { sb with clock := k1 } := rfl
                    rw [hbstateq]
                    simp only [hEval1]
                  · rw [bstHOL_resVar, hbst1]
                    have hloc : u1.locals = tb1.locals := by
                      rw [← hbst1]
                      rfl
                    rw [hloc]
                    exact ht1
                · rw [ite_eq_right hs] at h
                  exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | seq first second =>
            rw [holMrecSeq first second (bstHOL s)] at h
            obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
              ltreeTauBindSplit (fs := fs)
                (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  first (bstHOL s))
                (K := fun a => match a with
                  | .inl _ => ret (.inr (some .error, bstHOL s))
                  | .inr (result, state') =>
                      match result with
                      | none => tau (holBind
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            second state')
                          (fun a' => ret (.inr (match a' with
                            | .inl _ => (some .error, bstHOL s)
                            | .inr answer => answer))))
                      | some result => ret (.inr (some result, state'))) h
            obtain ⟨y, hy⟩ := holNondivINR fs first (bstHOL s) n' r' hT
            rw [hy] at hT hK
            rcases y with ⟨res1, tb1⟩
            have hlt1 : n' < m + 1 := by omega
            obtain ⟨k1, u1, hEval1, hbst1, hnt1⟩ :=
              ih n' hlt1 s first res1 tb1 hT
            have hfs1 : (u1.ffi.oracle, u1.ffi.ffiState) =
                (fs.1, (holCompFfi fs
                  (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                    first (bstHOL s))).2) :=
              evalFstEndpoint fs first s n' (res1, tb1) k1 res1 u1 hT hEval1 hnt1 rfl
            have hK1 : holLtree (γ := PanItreePayload width)
                (u1.ffi.oracle, u1.ffi.ffiState)
                (match (.inr (res1, tb1) : PanItreePayload width) with
                  | .inl _ => ret (.inr (some .error, bstHOL s))
                  | .inr (result, state') =>
                      match result with
                      | none => tau (holBind
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            second state')
                          (fun a' => ret (.inr (match a' with
                            | .inl _ => (some .error, bstHOL s)
                            | .inr answer => answer))))
                      | some result => ret (.inr (some result, state'))) =
                (tau^[n'']) (ret (.inr (res, t))) := by
              rw [hfs1]
              exact hK
            cases res1 with
            | none =>
                dsimp only at hK1
                cases n'' with
                | zero =>
                    rw [Function.iterate_zero_apply] at hK1
                    rw [holLtreeTau] at hK1
                    exact absurd hK1.symm (holRetNeTau _ _)
                | succ m2 =>
                    rw [Function.iterate_succ_apply'] at hK1
                    rw [holLtreeTau] at hK1
                    have hbind2 := tau_inj_eq hK1
                    obtain ⟨n2', r2', n2'', hT2, hK2, hsum2⟩ :=
                      ltreeBindSplit (fs := (u1.ffi.oracle, u1.ffi.ffiState))
                        (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          second tb1)
                        (K := fun a' => ret (.inr (match a' with
                          | .inl _ => (some .error, bstHOL s)
                          | .inr answer => answer))) hbind2
                    obtain ⟨y2, hy2⟩ := holNondivINR
                      (u1.ffi.oracle, u1.ffi.ffiState)
                      second tb1 n2' r2' hT2
                    rw [hy2] at hT2 hK2
                    rcases y2 with ⟨res2, tb2⟩
                    have hlt2 : n2' < m + 1 := by omega
                    have hT2' : holLtree (γ := PanItreePayload width)
                        (u1.ffi.oracle, u1.ffi.ffiState)
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          second (bstHOL u1)) =
                        (tau^[n2']) (ret (.inr (res2, tb2))) := by
                      rw [hbst1]
                      exact hT2
                    obtain ⟨k2, u2, hEval2, hbst2, hnt2⟩ :=
                      ih n2' hlt2 u1 second res2 tb2 hT2'
                    dsimp only at hK2
                    have hp2 : (res2, tb2) = (res, t) := by
                      have hinj : (res2, tb2) = (res, t) := by
                        have hp := ltreeRetEqPayload
                          (u1.ffi.oracle, u1.ffi.ffiState) hK2
                        cases hp
                        rfl
                      exact hinj
                    obtain ⟨hres2, ht2⟩ := Prod.mk.inj hp2
                    rw [hres2] at hEval2 hnt2
                    let C : Nat := max 0 (k2 - u1.clock)
                    have hFirstRun : evaluateHOLFiniteState
                        { s with clock := k1 + C } first =
                        (none, { u1 with clock := u1.clock + C }) := by
                      have hsh := evalAddClockEq first { s with clock := k1 }
                        none u1 C ⟨hEval1, by simp⟩
                      simpa only [Nat.add_sub_cancel_left] using hsh
                    have hC : k2 - u1.clock ≤ C := le_max_right _ _
                    have hk2D : k2 + (u1.clock + C - k2) = u1.clock + C := by omega
                    have hSecondRun : evaluateHOLFiniteState
                        { u1 with clock := u1.clock + C } second =
                        (res, { u2 with clock := u2.clock + (u1.clock + C - k2) }) := by
                      have hsh := evalAddClockEq second { u1 with clock := k2 }
                        res u2 (u1.clock + C - k2) ⟨hEval2, hnt2⟩
                      rw [hk2D] at hsh
                      exact hsh
                    refine ⟨k1 + C, { u2 with
                      clock := u2.clock + (u1.clock + C - k2) }, ?_, ?_, hnt2⟩
                    · rw [evaluateHOLFiniteState_seq_line780]
                      simp only [hFirstRun, hSecondRun]
                    · simpa only [bstHOL_setClock, hbst2] using ht2
            | some r =>
                dsimp only at hK1
                have hp : (some r, tb1) = (res, t) := by
                  have hinj := ltreeRetEqPayload
                    (u1.ffi.oracle, u1.ffi.ffiState) hK1
                  injection hinj with hpair
                obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                refine ⟨k1, u1, ?_, ?_, ?_⟩
                · rw [← hres, evaluateHOLFiniteState_seq_line780]
                  simp only [hEval1]
                · rw [hbst1, ht]
                · rw [← hres]
                  exact hnt1
        | ite guard thenBranch elseBranch =>
            rw [holMrecIf guard thenBranch elseBranch (bstHOL s)] at h
            cases hg : evalBStateHOLFinite (bstHOL s) guard with
            | none =>
                simp only [hg] at h
                exact False.elim (ltreeRetNeSucc fs _ _ m h)
            | some v =>
                simp only [hg] at h
                cases v with
                | val wv =>
                    cases wv with
                    | word bits =>
                        dsimp only at h
                        let p' : ProgHOL width :=
                          if bits ≠ 0 then thenBranch else elseBranch
                        obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                          ltreeTauBindSplit (fs := fs)
                            (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              p' (bstHOL s))
                            (K := fun a => ret (.inr (match a with
                              | .inl _ => (some .error, bstHOL s)
                              | .inr answer => answer))) h
                        obtain ⟨y, hy⟩ := holNondivINR fs p' (bstHOL s) n' r' hT
                        rw [hy] at hT hK
                        rcases y with ⟨res1, tb1⟩
                        have hlt1 : n' < m + 1 := by omega
                        obtain ⟨k1, u1, hEval1, hbst1, hnt1⟩ :=
                          ih n' hlt1 s p' res1 tb1 hT
                        have hfs1 : (u1.ffi.oracle, u1.ffi.ffiState) =
                            (fs.1, (holCompFfi fs
                              (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                p' (bstHOL s))).2) :=
                          evalFstEndpoint fs p' s n' (res1, tb1) k1 res1 u1
                            hT hEval1 hnt1 rfl
                        have hK1 : holLtree (γ := PanItreePayload width)
                            (u1.ffi.oracle, u1.ffi.ffiState)
                            (ret (.inr ((res1, tb1) :
                              Option (PanSemResultExact width) ×
                                PanBStateFiniteExact width))) =
                            (tau^[n'']) (ret (.inr (res, t))) := by
                          rw [hfs1]
                          have hk := hK
                          dsimp only at hk
                          exact hk
                        have hp : (res1, tb1) = (res, t) := by
                          have hinj := ltreeRetEqPayload
                            (u1.ffi.oracle, u1.ffi.ffiState) hK1
                          cases hinj
                          rfl
                        obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                        rw [hres] at hEval1
                        have hg' : @evalHOLExact width σ _ ({ s with clock := k1 } :
                            PanSemStateFiniteExact width σ).toExact
                            (fun address => Classical.propDecidable
                              (({ s with clock := k1 } : PanSemStateFiniteExact width σ).memaddrs
                                address)) guard =
                            some (.val (.word bits)) := by
                          simpa only [PanSemStateFiniteExact.evalHOLFinite] using
                            evalGuardAtClock s k1 guard (.val (.word bits)) hg
                        refine ⟨k1, u1, ?_, ?_, ?_⟩
                        · rw [evaluateHOLFiniteState_ite]
                          simp only [hg']
                          by_cases hz : bits = 0
                          · have hp' : p' = elseBranch := by
                              dsimp only [p']
                              rw [ite_eq_right (by simp [hz])]
                            rw [ite_eq_left hz]
                            rw [hp'] at hEval1
                            exact hEval1
                          · have hp' : p' = thenBranch := by
                              dsimp only [p']
                              rw [ite_eq_left hz]
                            rw [ite_eq_right hz]
                            rw [hp'] at hEval1
                            exact hEval1
                        · rw [hbst1, ht]
                        · rw [← hres]
                          exact hnt1
                | rStruct fields =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | nStruct name fields =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | «while» guard body =>
            rw [holMrecWhile guard body (bstHOL s)] at h
            cases hg : evalBStateHOLFinite (bstHOL s) guard with
            | none =>
                simp only [hg] at h
                exact False.elim (ltreeRetNeSucc fs _ _ m h)
            | some v =>
                simp only [hg] at h
                cases v with
                | val wv =>
                    cases wv with
                    | word bits =>
                        dsimp only at h
                        by_cases hz : bits = 0
                        · rw [ite_eq_left hz] at h
                          exact False.elim (ltreeRetNeSucc fs _ _ m h)
                        · rw [ite_eq_right hz] at h
                          let Kwhile : PanItreePayload width → HolPtree width :=
                            fun a => match a with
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
                          obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                            ltreeTauBindSplit (fs := fs)
                              (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                body (bstHOL s))
                              (K := Kwhile) h
                          obtain ⟨y, hy⟩ := holNondivINR fs body (bstHOL s) n' r' hT
                          rw [hy] at hT hK
                          rcases y with ⟨res1, tb1⟩
                          have hlt1 : n' < m + 1 := by omega
                          obtain ⟨k1, u1, hEval1, hbst1, hnt1⟩ :=
                            ih n' hlt1 s body res1 tb1 hT
                          have hfs1 : (u1.ffi.oracle, u1.ffi.ffiState) =
                              (fs.1, (holCompFfi fs
                                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                  body (bstHOL s))).2) :=
                            evalFstEndpoint fs body s n' (res1, tb1) k1 res1 u1
                              hT hEval1 hnt1 rfl
                          have hK1 : holLtree (γ := PanItreePayload width)
                              (u1.ffi.oracle, u1.ffi.ffiState)
                              (Kwhile (.inr (res1, tb1))) =
                              (tau^[n'']) (ret (.inr (res, t))) := by
                            rw [hfs1]
                            exact hK
                          cases res1 with
                          | none =>
                              have hK1' : holLtree (γ := PanItreePayload width)
                                  (u1.ffi.oracle, u1.ffi.ffiState)
                                  (tau (hProgMrec
                                    (β := HolFfiOutcome ⊕ List (BitVec 8))
                                    (.while guard body) tb1)) =
                                  (tau^[n'']) (ret (.inr (res, t))) := by
                                simpa only [Kwhile] using hK1
                              cases n'' with
                              | zero =>
                                  rw [Function.iterate_zero_apply,
                                    holLtreeTau] at hK1'
                                  exact absurd hK1'.symm (holRetNeTau _ _)
                              | succ m2 =>
                                  rw [Function.iterate_succ_apply',
                                    holLtreeTau] at hK1'
                                  have hLw := tau_inj_eq hK1'
                                  have hLw' : holLtree (γ := PanItreePayload width)
                                      (u1.ffi.oracle, u1.ffi.ffiState)
                                      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (.while guard body) (bstHOL u1)) =
                                      (tau^[m2]) (ret (.inr (res, t))) := by
                                    rw [hbst1]
                                    exact hLw
                                  have hlt2 : m2 < m + 1 := by omega
                                  obtain ⟨k2, u2, hEvalW, hbst2, hnt2⟩ :=
                                    ih m2 hlt2 u1 (.while guard body) res t hLw'
                                  let C : Nat := max 0 (k2 - u1.clock)
                                  have hBodyRun : evaluateHOLFiniteState
                                      { s with clock := k1 + C } body =
                                      (none, { u1 with clock := u1.clock + C }) := by
                                    have hsh := evalAddClockEq body { s with clock := k1 }
                                      none u1 C ⟨hEval1, by simp⟩
                                    simpa only [Nat.add_sub_cancel_left] using hsh
                                  have hC : k2 - u1.clock ≤ C := le_max_right _ _
                                  have hk2D : k2 + (u1.clock + C - k2) = u1.clock + C := by
                                    omega
                                  have hWhileRun : evaluateHOLFiniteState
                                      { u1 with clock := u1.clock + C }
                                      (.while guard body) =
                                      (res, { u2 with
                                        clock := u2.clock + (u1.clock + C - k2) }) := by
                                    have hsh := evalAddClockEq (.while guard body)
                                      { u1 with clock := k2 } res u2
                                      (u1.clock + C - k2) ⟨hEvalW, hnt2⟩
                                    rw [hk2D] at hsh
                                    exact hsh
                                  refine ⟨k1 + C + 1, { u2 with
                                    clock := u2.clock + (u1.clock + C - k2) },
                                    ?_, ?_, hnt2⟩
                                  · rw [evaluateWhileStep guard body s (k1 + C) bits
                                      hz hg]
                                    simp only [hBodyRun, hWhileRun]
                                  · simp only [bstHOL_setClock, hbst2]
                          | some r =>
                              cases r with
                              | «break» =>
                                  have hK1' : holLtree (γ := PanItreePayload width)
                                      (u1.ffi.oracle, u1.ffi.ffiState)
                                      (ret (.inr ((none, tb1) :
                                        Option (PanSemResultExact width) ×
                                          PanBStateFiniteExact width))) =
                                      (tau^[n'']) (ret (.inr (res, t))) := by
                                    simpa only [Kwhile] using hK1
                                  have hp : (none, tb1) = (res, t) := by
                                    have hinj := ltreeRetEqPayload
                                      (u1.ffi.oracle, u1.ffi.ffiState) hK1'
                                    cases hinj
                                    rfl
                                  obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                  rw [← hres]
                                  refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                                  · rw [evaluateWhileStep guard body s k1 bits hz hg]
                                    simp only [hEval1]
                                  · rw [hbst1, ht]
                                  · simp
                              | «continue» =>
                                  have hK1' : holLtree (γ := PanItreePayload width)
                                      (u1.ffi.oracle, u1.ffi.ffiState)
                                      (tau (hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (.while guard body) tb1)) =
                                      (tau^[n'']) (ret (.inr (res, t))) := by
                                    simpa only [Kwhile] using hK1
                                  cases n'' with
                                  | zero =>
                                      rw [Function.iterate_zero_apply,
                                        holLtreeTau] at hK1'
                                      exact absurd hK1'.symm (holRetNeTau _ _)
                                  | succ m2 =>
                                      rw [Function.iterate_succ_apply',
                                        holLtreeTau] at hK1'
                                      have hLw := tau_inj_eq hK1'
                                      have hLw' : holLtree (γ := PanItreePayload width)
                                          (u1.ffi.oracle, u1.ffi.ffiState)
                                          (hProgMrec
                                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            (.while guard body) (bstHOL u1)) =
                                          (tau^[m2]) (ret (.inr (res, t))) := by
                                        rw [hbst1]
                                        exact hLw
                                      have hlt2 : m2 < m + 1 := by omega
                                      obtain ⟨k2, u2, hEvalW, hbst2, hnt2⟩ :=
                                        ih m2 hlt2 u1 (.while guard body) res t hLw'
                                      let C : Nat := max 0 (k2 - u1.clock)
                                      have hBodyRun : evaluateHOLFiniteState
                                          { s with clock := k1 + C } body =
                                          (some .continue, { u1 with
                                            clock := u1.clock + C }) := by
                                        have hsh := evalAddClockEq body
                                          { s with clock := k1 } (some .continue) u1 C
                                          ⟨hEval1, hnt1⟩
                                        simpa only [Nat.add_sub_cancel_left] using hsh
                                      have hC : k2 - u1.clock ≤ C := le_max_right _ _
                                      have hk2D :
                                          k2 + (u1.clock + C - k2) = u1.clock + C := by
                                        omega
                                      have hWhileRun : evaluateHOLFiniteState
                                          { u1 with clock := u1.clock + C }
                                          (.while guard body) =
                                          (res, { u2 with
                                            clock := u2.clock + (u1.clock + C - k2) }) := by
                                        have hsh := evalAddClockEq (.while guard body)
                                          { u1 with clock := k2 } res u2
                                          (u1.clock + C - k2) ⟨hEvalW, hnt2⟩
                                        rw [hk2D] at hsh
                                        exact hsh
                                      refine ⟨k1 + C + 1, { u2 with
                                        clock := u2.clock + (u1.clock + C - k2) },
                                        ?_, ?_, hnt2⟩
                                      · rw [evaluateWhileStep guard body s (k1 + C) bits
                                          hz hg]
                                        simp only [hBodyRun, hWhileRun]
                                      · simp only [bstHOL_setClock, hbst2]
                              | error =>
                                  have hK1' : holLtree (γ := PanItreePayload width)
                                      (u1.ffi.oracle, u1.ffi.ffiState)
                                      (ret (.inr ((some .error, tb1) :
                                        Option (PanSemResultExact width) ×
                                          PanBStateFiniteExact width))) =
                                      (tau^[n'']) (ret (.inr (res, t))) := by
                                    simpa only [Kwhile] using hK1
                                  have hp : (some .error, tb1) = (res, t) := by
                                    have hinj := ltreeRetEqPayload
                                      (u1.ffi.oracle, u1.ffi.ffiState) hK1'
                                    cases hinj
                                    rfl
                                  obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                  rw [← hres]
                                  refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                                  · rw [evaluateWhileStep guard body s k1 bits hz hg]
                                    simp only [hEval1]
                                  · rw [hbst1, ht]
                                  · simp
                              | timeOut =>
                                  exact absurd hnt1 (by simp)
                              | returned value =>
                                  have hK1' : holLtree (γ := PanItreePayload width)
                                      (u1.ffi.oracle, u1.ffi.ffiState)
                                      (ret (.inr ((some (.returned value), tb1) :
                                        Option (PanSemResultExact width) ×
                                          PanBStateFiniteExact width))) =
                                      (tau^[n'']) (ret (.inr (res, t))) := by
                                    simpa only [Kwhile] using hK1
                                  have hp : (some (.returned value), tb1) = (res, t) := by
                                    have hinj := ltreeRetEqPayload
                                      (u1.ffi.oracle, u1.ffi.ffiState) hK1'
                                    cases hinj
                                    rfl
                                  obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                  rw [← hres]
                                  refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                                  · rw [evaluateWhileStep guard body s k1 bits hz hg]
                                    simp only [hEval1]
                                  · rw [hbst1, ht]
                                  · simp
                              | exception eid exn =>
                                  have hK1' : holLtree (γ := PanItreePayload width)
                                      (u1.ffi.oracle, u1.ffi.ffiState)
                                      (ret (.inr ((some (.exception eid exn), tb1) :
                                        Option (PanSemResultExact width) ×
                                          PanBStateFiniteExact width))) =
                                      (tau^[n'']) (ret (.inr (res, t))) := by
                                    simpa only [Kwhile] using hK1
                                  have hp : (some (.exception eid exn), tb1) = (res, t) := by
                                    have hinj := ltreeRetEqPayload
                                      (u1.ffi.oracle, u1.ffi.ffiState) hK1'
                                    cases hinj
                                    rfl
                                  obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                  rw [← hres]
                                  refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                                  · rw [evaluateWhileStep guard body s k1 bits hz hg]
                                    simp only [hEval1]
                                  · rw [hbst1, ht]
                                  · simp
                              | finalFfi fe =>
                                  have hK1' : holLtree (γ := PanItreePayload width)
                                      (u1.ffi.oracle, u1.ffi.ffiState)
                                      (ret (.inr ((some (.finalFfi fe), tb1) :
                                        Option (PanSemResultExact width) ×
                                          PanBStateFiniteExact width))) =
                                      (tau^[n'']) (ret (.inr (res, t))) := by
                                    simpa only [Kwhile] using hK1
                                  have hp : (some (.finalFfi fe), tb1) = (res, t) := by
                                    have hinj := ltreeRetEqPayload
                                      (u1.ffi.oracle, u1.ffi.ffiState) hK1'
                                    cases hinj
                                    rfl
                                  obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                  rw [← hres]
                                  refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                                  · rw [evaluateWhileStep guard body s k1 bits hz hg]
                                    simp only [hEval1]
                                  · rw [hbst1, ht]
                                  · simp
                | rStruct fields =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | nStruct name fields =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | call callType functionName arguments =>
            rw [holMrecCall callType functionName arguments (bstHOL s)] at h
            simp only [holMapMEvalClassical] at h
            cases hm : arguments.mapM (fun e => @evalBStateHOLFinite width _ (bstHOL s)
                (fun address => Classical.propDecidable
                  ((bstHOL s).memaddrs address)) e) with
            | none =>
                simp only [hm] at h
                exact False.elim (ltreeRetNeSucc fs _ _ m h)
            | some args =>
                simp only [hm] at h
                cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL
                    (bstHOL s).code functionName args with
                | none =>
                    simp only [hl] at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | some entry =>
                    obtain ⟨calleeProgram, newLocals, returnShape⟩ := entry
                    simp only [hl] at h
                    obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                      ltreeTauBindSplit (fs := fs)
                        (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram { bstHOL s with locals := newLocals })
                        (K := fun a => holMrec hProgStep
                          (hHandleCallRet callType returnShape (bstHOL s) a)) h
                    obtain ⟨y, hy⟩ := holNondivINR fs calleeProgram
                      { bstHOL s with locals := newLocals } n' r' hT
                    rw [hy] at hT hK
                    rcases y with ⟨resCal, tbCal⟩
                    let scal := callEntryStateHOLFinite s newLocals
                    have hT' : holLtree (γ := PanItreePayload width)
                        (scal.ffi.oracle, scal.ffi.ffiState)
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram (bstHOL scal)) =
                        (tau^[n']) (ret (.inr (resCal, tbCal))) := by
                      have hffiScal : (scal.ffi.oracle, scal.ffi.ffiState) = fs := by
                        dsimp only [scal, callEntryStateHOLFinite, fs]
                      have hbstScal : bstHOL scal =
                          { bstHOL s with locals := newLocals } :=
                        bstHOL_callEntry s newLocals
                      rw [hffiScal, hbstScal]
                      exact hT
                    have hlt1 : n' < m + 1 := by omega
                    obtain ⟨k1, u1, hEval1, hbst1, hnt1⟩ :=
                      ih n' hlt1 scal calleeProgram resCal tbCal hT'
                    have hfs1 : (u1.ffi.oracle, u1.ffi.ffiState) =
                        (fs.1, (holCompFfi fs
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            calleeProgram (bstHOL scal))).2) := by
                      apply evalFstEndpoint fs calleeProgram scal n' (resCal, tbCal)
                        k1 resCal u1 hT' hEval1 hnt1
                      rfl
                    have hK1 : holLtree (γ := PanItreePayload width)
                        (u1.ffi.oracle, u1.ffi.ffiState)
                        (holMrec hProgStep
                          (hHandleCallRet (ζ := HolFfiOutcome ⊕ List (BitVec 8))
                            callType returnShape (bstHOL s)
                            (.inr (resCal, tbCal)))) =
                        (tau^[n'']) (ret (.inr (res, t))) := by
                      rw [hfs1]
                      exact hK
                    rw [holMrecHandleCallRetLemma callType returnShape (bstHOL s)
                      (.inr (resCal, tbCal))] at hK1
                    have hArgsBase : s.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (s.memaddrs a))
                        arguments = some args :=
                      evalListBaseClassical s arguments args hm
                    have hlFin : PanSemStateFiniteExact.lookupCodeHOLFinite
                        ((bstHOL s).code.lookup) functionName args =
                        some (calleeProgram, newLocals, returnShape) := hl
                    let P0 : PanSemStateFiniteExact width σ := { s with clock := k1 + 1 }
                    have hArgsP0 : P0.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (P0.memaddrs a))
                        arguments = some args := by
                      dsimp only [P0]
                      exact evalListShift s (k1 + 1) arguments args hArgsBase
                    have hLookP0 : PanSemStateFiniteExact.lookupCodeHOLFinite
                        (P0.code.lookup) functionName args =
                        some (calleeProgram, newLocals, returnShape) := by
                      dsimp only [P0]
                      simpa only [bstHOL] using hlFin
                    have hclockP0 : P0.clock ≠ 0 := by
                      dsimp only [P0]
                      omega
                    have hEntry0 : callEntryStateHOLFinite P0 newLocals =
                        ({ scal with clock := k1 } :
                          PanSemStateFiniteExact width σ) := by
                      rfl
                    cases resCal with
                    | none =>
                        dsimp only at hK1
                        have hp : (some .error, tbCal) = (res, t) := by
                          have hinj := ltreeRetEqPayload
                            (u1.ffi.oracle, u1.ffi.ffiState) hK1
                          cases hinj
                          rfl
                        obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                        rw [← hres]
                        let P : PanSemStateFiniteExact width σ := { s with clock := k1 + 1 }
                        have hArgsP : P.evalListHOLFinite
                            (h := fun a => Classical.propDecidable (P.memaddrs a))
                            arguments = some args := by
                          dsimp only [P]
                          exact evalListShift s (k1 + 1) arguments args hArgsBase
                        have hLookP : PanSemStateFiniteExact.lookupCodeHOLFinite
                            (P.code.lookup) functionName args =
                            some (calleeProgram, newLocals, returnShape) := by
                          dsimp only [P]
                          simpa only [bstHOL] using hlFin
                        have hclockNon : P.clock ≠ 0 := by
                          dsimp only [P]
                          omega
                        have hEntryEq : callEntryStateHOLFinite P newLocals =
                            ({ scal with clock := k1 } :
                              PanSemStateFiniteExact width σ) := by
                          rfl
                        refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                        · rw [show ({ s with clock := k1 + 1 } :
                              PanSemStateFiniteExact width σ) = P from rfl]
                          rw [evaluateHOLFiniteState_eq_evaluate_def]
                          dsimp only
                          simp only [hArgsP, hLookP, ite_eq_right hclockNon, hEntryEq, hEval1]
                        · rw [hbst1, ht]
                        · simp
                    | some r =>
                        cases r with
                        | «break» =>
                            dsimp only at hK1
                            have hp : (some .error, tbCal) = (res, t) := by
                              have hinj := ltreeRetEqPayload
                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                              cases hinj
                              rfl
                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                            rw [← hres]
                            have hcall := evalCallStep P0 callType functionName arguments args
                              calleeProgram newLocals returnShape (some .break) u1
                              hArgsP0 hLookP0 hclockP0 (hEntry0.symm ▸ hEval1)
                            refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                            · rw [show ({ s with clock := k1 + 1 } :
                                  PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                            · rw [hbst1, ht]
                            · simp
                        | «continue» =>
                            dsimp only at hK1
                            have hp : (some .error, tbCal) = (res, t) := by
                              have hinj := ltreeRetEqPayload
                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                              cases hinj
                              rfl
                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                            rw [← hres]
                            have hcall := evalCallStep P0 callType functionName arguments args
                              calleeProgram newLocals returnShape (some .continue) u1
                              hArgsP0 hLookP0 hclockP0 (hEntry0.symm ▸ hEval1)
                            refine ⟨k1 + 1, u1, ?_,
                              by rw [hbst1, ht], by simp⟩
                            rw [show ({ s with clock := k1 + 1 } :
                                  PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                        | timeOut =>
                            exact absurd rfl hnt1
                        | error =>
                            dsimp only at hK1
                            have hp : (some .error, emptyLocalsBState tbCal) = (res, t) := by
                              have hinj := ltreeRetEqPayload
                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                              cases hinj
                              rfl
                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                            rw [← hres]
                            have hcall := evalCallStep P0 callType functionName arguments args
                              calleeProgram newLocals returnShape (some .error) u1
                              hArgsP0 hLookP0 hclockP0 (hEntry0.symm ▸ hEval1)
                            refine ⟨k1 + 1, emptyLocalsHOLFinite u1,
                              ?_, by rw [bstHOL_emptyLocals, hbst1, ht], by simp⟩
                            rw [show ({ s with clock := k1 + 1 } :
                                  PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                        | finalFfi fe =>
                            dsimp only at hK1
                            have hp : (some (.finalFfi fe), emptyLocalsBState tbCal) =
                                (res, t) := by
                              have hinj := ltreeRetEqPayload
                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                              cases hinj
                              rfl
                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                            rw [← hres]
                            have hcall := evalCallStep P0 callType functionName arguments args
                              calleeProgram newLocals returnShape (some (.finalFfi fe)) u1
                              hArgsP0 hLookP0 hclockP0 (hEntry0.symm ▸ hEval1)
                            refine ⟨k1 + 1, emptyLocalsHOLFinite u1,
                              ?_, by rw [bstHOL_emptyLocals, hbst1, ht], by simp⟩
                            rw [show ({ s with clock := k1 + 1 } :
                                  PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                        | returned value =>
                            dsimp only at hK1
                            by_cases hs : shapeEqHOL (shapeOfHOLExact value) returnShape = true
                            · have hnot : ¬ (shapeEqHOL (shapeOfHOLExact value) returnShape =
                                  false) := by simp [hs]
                              rw [ite_eq_right hnot] at hK1
                              cases callType with
                              | none =>
                                  dsimp only at hK1
                                  have hp : (some (.returned value),
                                      emptyLocalsBState tbCal) = (res, t) := by
                                    have hinj := ltreeRetEqPayload
                                      (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                    cases hinj
                                    rfl
                                  obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                  rw [← hres]
                                  have hcall := evalCallStep P0
                                    (none : Option (Option (VarKind × MlS) ×
                                      Option (MlS × MlS × ProgHOL width)))
                                    functionName arguments args calleeProgram newLocals
                                    returnShape (some (.returned value)) u1
                                    hArgsP0 hLookP0 hclockP0 (hEntry0.symm ▸ hEval1)
                                  refine ⟨k1 + 1, emptyLocalsHOLFinite u1,
                                    ?_, by rw [bstHOL_emptyLocals, hbst1, ht], by simp⟩
                                  rw [show ({ s with clock := k1 + 1 } :
                                        PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                                  simp only [hs, ite_true]
                              | some inner =>
                                  rcases inner with ⟨kindOpt, handlerOpt⟩
                                  cases kindOpt with
                                  | none =>
                                      dsimp only at hK1
                                      have hp : (none,
                                          { tbCal with locals := (bstHOL s).locals }) =
                                          (res, t) := by
                                        have hinj := ltreeRetEqPayload
                                          (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                        cases hinj
                                        rfl
                                      obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                      rw [← hres]
                                      have hcall := evalCallStep P0
                                        (some (none, handlerOpt)) functionName arguments
                                        args calleeProgram newLocals returnShape
                                        (some (.returned value)) u1 hArgsP0 hLookP0
                                        hclockP0 (hEntry0.symm ▸ hEval1)
                                      refine ⟨k1 + 1,
                                        { u1 with locals := P0.locals },
                                        ?_, ?_, by simp⟩
                                      · rw [show ({ s with clock := k1 + 1 } :
                                            PanSemStateFiniteExact width σ) = P0 from rfl,
                                          hcall]
                                        simp only [hs, ite_true]
                                      · rw [bstHOL_setLocals, hbst1]
                                        have hloc : P0.locals = (bstHOL s).locals := rfl
                                        rw [hloc, ht]
                                  | some binding =>
                                      rcases binding with ⟨kind, name⟩
                                      dsimp only at hK1
                                      by_cases hv : isValidValueBState (bstHOL s) kind name
                                          value = true
                                      · rw [ite_eq_left hv] at hK1
                                        have hp : (none,
                                            setKvarBState kind name value
                                              { tbCal with locals := (bstHOL s).locals }) =
                                            (res, t) := by
                                          have hinj := ltreeRetEqPayload
                                            (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                          cases hinj
                                          rfl
                                        obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                        rw [← hres]
                                        have hvP : isValidValueHOLExact P0.toExact kind name
                                            value = true := by
                                          rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq]
                                          rw [isValidValueBst]
                                          simpa only [P0, bstHOL_setClock] using hv
                                        have hcall := evalCallStep P0
                                          (some (some (kind, name), handlerOpt))
                                          functionName arguments args calleeProgram
                                          newLocals returnShape (some (.returned value)) u1
                                          hArgsP0 hLookP0 hclockP0
                                          (hEntry0.symm ▸ hEval1)
                                        refine ⟨k1 + 1,
                                          setKvarHOLFinite kind name value
                                            { u1 with locals := P0.locals },
                                          ?_, ?_, by simp⟩
                                        · rw [show ({ s with clock := k1 + 1 } :
                                              PanSemStateFiniteExact width σ) = P0 from rfl,
                                            hcall]
                                          simp only [hs, ite_true, hvP, ite_true]
                                        · rw [bstHOL_setKvar, bstHOL_setLocals, hbst1]
                                          have hloc : P0.locals = (bstHOL s).locals := rfl
                                          rw [hloc, ht]
                                      · have hvf : isValidValueBState (bstHOL s) kind name value =
                                            false := by
                                          cases h : isValidValueBState (bstHOL s) kind name
                                              value
                                          all_goals simp_all
                                        have hnot : ¬ isValidValueBState (bstHOL s) kind name
                                            value = true := by simp [hvf]
                                        rw [ite_eq_right hnot] at hK1
                                        have hp : (some .error, tbCal) = (res, t) := by
                                          have hinj := ltreeRetEqPayload
                                            (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                          cases hinj
                                          rfl
                                        obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                        rw [← hres]
                                        have hvP : isValidValueHOLExact P0.toExact kind name
                                            value = false := by
                                          rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq]
                                          rw [isValidValueBst]
                                          simpa only [P0, bstHOL_setClock] using hvf
                                        have hcall := evalCallStep P0
                                          (some (some (kind, name), handlerOpt))
                                          functionName arguments args calleeProgram
                                          newLocals returnShape (some (.returned value)) u1
                                          hArgsP0 hLookP0 hclockP0
                                          (hEntry0.symm ▸ hEval1)
                                        refine ⟨k1 + 1, u1,
                                          ?_, by rw [hbst1, ht], by simp⟩
                                        rw [show ({ s with clock := k1 + 1 } :
                                              PanSemStateFiniteExact width σ) = P0 from rfl,
                                            hcall]
                                        simp only [hs, ite_true, hvP, Bool.false_eq_true,
                                          ite_false]
                            · have hfalse : shapeEqHOL (shapeOfHOLExact value) returnShape =
                                  false := by
                                cases h : shapeEqHOL (shapeOfHOLExact value) returnShape
                                all_goals simp_all
                              rw [ite_eq_left hfalse] at hK1
                              have hp : (some .error, tbCal) = (res, t) := by
                                have hinj := ltreeRetEqPayload
                                  (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                cases hinj
                                rfl
                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                              rw [← hres]
                              have hcall := evalCallStep P0 callType functionName
                                arguments args calleeProgram newLocals returnShape
                                (some (.returned value)) u1 hArgsP0 hLookP0 hclockP0
                                (hEntry0.symm ▸ hEval1)
                              refine ⟨k1 + 1, u1,
                                ?_, by rw [hbst1, ht], by simp⟩
                              rw [show ({ s with clock := k1 + 1 } :
                                    PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                              simp only [hfalse, Bool.false_eq_true, ite_false]
                        | exception eid exn =>
                            dsimp only at hK1
                            cases callType with
                            | none =>
                                dsimp only at hK1
                                have hp : (some (.exception eid exn),
                                    emptyLocalsBState tbCal) = (res, t) := by
                                  have hinj := ltreeRetEqPayload
                                    (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                  cases hinj
                                  rfl
                                obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                rw [← hres]
                                have hcall := evalCallStep P0
                                  (none : Option (Option (VarKind × MlS) ×
                                    Option (MlS × MlS × ProgHOL width)))
                                  functionName arguments args calleeProgram newLocals
                                  returnShape (some (.exception eid exn)) u1
                                  hArgsP0 hLookP0 hclockP0 (hEntry0.symm ▸ hEval1)
                                refine ⟨k1 + 1, emptyLocalsHOLFinite u1,
                                  ?_, by rw [bstHOL_emptyLocals, hbst1, ht], by simp⟩
                                rw [show ({ s with clock := k1 + 1 } :
                                      PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                            | some inner =>
                                rcases inner with ⟨kindOpt, handlerOpt⟩
                                cases handlerOpt with
                                | none =>
                                    dsimp only [hHandleCallRet] at hK1
                                    have hp : (some (.exception eid exn),
                                        emptyLocalsBState tbCal) = (res, t) := by
                                      have hinj := ltreeRetEqPayload
                                        (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                      cases hinj
                                      rfl
                                    obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                    rw [← hres]
                                    have hcall := evalCallStep P0 (some (kindOpt, none))
                                      functionName arguments args calleeProgram
                                      newLocals returnShape (some (.exception eid exn))
                                      u1 hArgsP0 hLookP0 hclockP0
                                      (hEntry0.symm ▸ hEval1)
                                    refine ⟨k1 + 1, emptyLocalsHOLFinite u1,
                                      ?_, by rw [bstHOL_emptyLocals, hbst1, ht], by simp⟩
                                    rw [show ({ s with clock := k1 + 1 } :
                                          PanSemStateFiniteExact width σ) = P0 from rfl,
                                        hcall]
                                | some handlerInfo =>
                                    rcases handlerInfo with
                                      ⟨handlerId, handlerVar, handlerProgram⟩
                                    dsimp only [hHandleCallRet] at hK1
                                    by_cases he : eid = handlerId
                                    · rw [ite_eq_left he] at hK1
                                      cases hsl : (bstHOL s).eshapes.lookup eid with
                                      | none =>
                                          rw [hsl] at hK1
                                          have hp : (some .error, tbCal) = (res, t) := by
                                            have hinj := ltreeRetEqPayload
                                              (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                            cases hinj
                                            rfl
                                          obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                          rw [← hres]
                                          have hslP : P0.eshapes.lookup eid = none := by
                                            simpa only [P0, bstHOL] using hsl
                                          have hcall := evalCallStep P0
                                            (some (kindOpt, some
                                              (handlerId, handlerVar, handlerProgram)))
                                            functionName arguments args calleeProgram
                                            newLocals returnShape
                                            (some (.exception eid exn)) u1
                                            hArgsP0 hLookP0 hclockP0
                                            (hEntry0.symm ▸ hEval1)
                                          refine ⟨k1 + 1, u1,
                                            ?_, by rw [hbst1, ht], by simp⟩
                                          rw [show ({ s with clock := k1 + 1 } :
                                                PanSemStateFiniteExact width σ) = P0 from rfl,
                                              hcall]
                                          dsimp only
                                          rw [ite_eq_left he, hslP]
                                      | some sh =>
                                          rw [hsl] at hK1
                                          dsimp only at hK1
                                          by_cases hcond :
                                              shapeEqHOL (shapeOfHOLExact exn) sh = true ∧
                                                isValidValueBState (bstHOL s) .local handlerVar
                                                  exn = true
                                          · rw [ite_eq_left hcond] at hK1
                                            cases n'' with
                                            | zero =>
                                                rw [Function.iterate_zero_apply,
                                                  holLtreeTau] at hK1
                                                exact absurd hK1 (holRetNeTau _ _).symm
                                            | succ m2 =>
                                                rw [Function.iterate_succ_apply',
                                                  holLtreeTau] at hK1
                                                have hbindH := tau_inj_eq hK1
                                                let hstate := setVarHOLFinite handlerVar exn
                                                  { u1 with locals := s.locals }
                                                let Kh : PanItreePayload width → HolPtree width :=
                                                  fun a => holMrec hProgStep
                                                    (ret (.inr (match a with
                                                      | .inl _ => (some .error, tbCal)
                                                      | .inr answer' => answer')))
                                                obtain ⟨nH, rH, nKH, hTH, hKH, hsumH⟩ :=
                                                  ltreeBindSplit
                                                    (fs := (u1.ffi.oracle, u1.ffi.ffiState))
                                                    (T := hProgMrec
                                                      (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                      handlerProgram
                                                      (setVarBState handlerVar exn
                                                        { tbCal with
                                                          locals := (bstHOL s).locals }))
                                                    (K := Kh) hbindH
                                                obtain ⟨yH, hyH⟩ := holNondivINR
                                                  (u1.ffi.oracle, u1.ffi.ffiState)
                                                  handlerProgram
                                                  (setVarBState handlerVar exn
                                                    { tbCal with locals := (bstHOL s).locals })
                                                  nH rH hTH
                                                rw [hyH] at hTH hKH
                                                rcases yH with ⟨resH, tbH⟩
                                                have hbstate : bstHOL hstate =
                                                    setVarBState handlerVar exn
                                                      { tbCal with
                                                        locals := (bstHOL s).locals } := by
                                                  dsimp only [hstate]
                                                  rw [bstHOL_setVar, bstHOL_setLocals, hbst1]
                                                  have hloc : s.locals = (bstHOL s).locals := rfl
                                                  rw [hloc]
                                                have hffiH :
                                                    (hstate.ffi.oracle, hstate.ffi.ffiState) =
                                                    (u1.ffi.oracle, u1.ffi.ffiState) := rfl
                                                have hTH' : holLtree
                                                    (γ := PanItreePayload width)
                                                    (hstate.ffi.oracle, hstate.ffi.ffiState)
                                                    (hProgMrec
                                                      (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                      handlerProgram (bstHOL hstate)) =
                                                    (tau^[nH])
                                                      (ret (.inr (resH, tbH))) := by
                                                  rw [hffiH, hbstate]
                                                  exact hTH
                                                have hltH : nH < m + 1 := by omega
                                                obtain ⟨kH, uH, hEvalH, hbstH, hntH⟩ :=
                                                  ih nH hltH hstate handlerProgram resH tbH hTH'
                                                have hKH' := hKH
                                                dsimp only [Kh] at hKH'
                                                simp only [holMrec_simps_ret] at hKH'
                                                have hpKH : (resH, tbH) = (res, t) := by
                                                  have hinj := ltreeRetEqPayload
                                                    (u1.ffi.oracle, u1.ffi.ffiState) hKH'
                                                  cases hinj
                                                  rfl
                                                obtain ⟨hresH, htH⟩ := Prod.mk.inj hpKH
                                                rw [hresH] at hEvalH hntH
                                                let C : Nat := max 0 (kH - u1.clock)
                                                have hC : kH - u1.clock ≤ C :=
                                                  le_max_right _ _
                                                have hkHD :
                                                    kH + (u1.clock + C - kH) =
                                                      u1.clock + C := by omega
                                                have hCalShift := evalAddClockEq calleeProgram
                                                  { scal with clock := k1 }
                                                  (some (.exception eid exn)) u1 C
                                                  ⟨hEval1, hnt1⟩
                                                have hHandShift := evalAddClockEq handlerProgram
                                                  { hstate with clock := kH } res uH
                                                  (u1.clock + C - kH) ⟨hEvalH, hntH⟩
                                                rw [hkHD] at hHandShift
                                                let P : PanSemStateFiniteExact width σ :=
                                                  { s with clock := k1 + C + 1 }
                                                have hArgsP : P.evalListHOLFinite
                                                    (h := fun a => Classical.propDecidable
                                                      (P.memaddrs a)) arguments =
                                                    some args := by
                                                  dsimp only [P]
                                                  exact evalListShift s (k1 + C + 1)
                                                    arguments args hArgsBase
                                                have hLookP :
                                                    PanSemStateFiniteExact.lookupCodeHOLFinite
                                                      (P.code.lookup) functionName args =
                                                    some (calleeProgram, newLocals,
                                                      returnShape) := by
                                                  dsimp only [P]
                                                  simpa only [bstHOL] using hlFin
                                                have hclockP : P.clock ≠ 0 := by
                                                  dsimp only [P]
                                                  omega
                                                have hpc : k1 + C + 1 - 1 = k1 + C := by omega
                                                have hEntryP : callEntryStateHOLFinite P
                                                    newLocals =
                                                    ({ scal with clock := k1 + C } :
                                                      PanSemStateFiniteExact width σ) := by
                                                  dsimp only [P, scal, callEntryStateHOLFinite]
                                                  rw [hpc]
                                                have hEvalEntry : evaluateHOLFiniteState
                                                    (callEntryStateHOLFinite P newLocals)
                                                    calleeProgram =
                                                    (some (.exception eid exn),
                                                      { u1 with clock := u1.clock + C }) := by
                                                  rw [hEntryP]
                                                  exact hCalShift
                                                have hcall := evalCallStep P
                                                  (some (kindOpt, some (handlerId,
                                                    handlerVar, handlerProgram)))
                                                  functionName arguments args calleeProgram
                                                  newLocals returnShape
                                                  (some (.exception eid exn))
                                                  ({ u1 with clock := u1.clock + C })
                                                  hArgsP hLookP hclockP hEvalEntry
                                                have hslP : P.eshapes.lookup eid = some sh := by
                                                  simpa only [P, bstHOL] using hsl
                                                have hvP : isValidValueHOLExact P.toExact .local
                                                    handlerVar exn = true := by
                                                  rw [← isValidValueHOLFinite_eq]
                                                  rw [isValidValueBst]
                                                  dsimp only [P]
                                                  rw [bstHOL_setClock]
                                                  exact hcond.2
                                                have hcondP :
                                                    (shapeEqHOL (shapeOfHOLExact exn) sh &&
                                                      isValidValueHOLExact P.toExact .local
                                                        handlerVar exn) = true := by
                                                  simp [hcond.1, hvP]
                                                have hstateC_eq : setVarHOLFinite handlerVar exn
                                                    { { u1 with clock := u1.clock + C } with
                                                      locals := P.locals } =
                                                    { hstate with clock := u1.clock + C } := by
                                                  dsimp only [P, hstate, setVarHOLFinite]
                                                refine ⟨k1 + C + 1, { uH with
                                                  clock := uH.clock + (u1.clock + C - kH) },
                                                  ?_, ?_, hntH⟩
                                                · rw [show ({ s with clock := k1 + C + 1 } :
                                                      PanSemStateFiniteExact width σ) = P from rfl,
                                                    hcall]
                                                  dsimp only
                                                  rw [ite_eq_left he, hslP]
                                                  dsimp only
                                                  rw [ite_eq_left hcondP, hstateC_eq]
                                                  exact hHandShift
                                                · rw [bstHOL_setClock, hbstH, htH]
                                          · have hnot : ¬ (shapeEqHOL (shapeOfHOLExact exn) sh =
                                                true ∧ isValidValueBState (bstHOL s) .local
                                                  handlerVar exn = true) := by simp [hcond]
                                            rw [ite_eq_right hnot] at hK1
                                            have hp : (some .error, tbCal) = (res, t) := by
                                              have hinj := ltreeRetEqPayload
                                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                              cases hinj
                                              rfl
                                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                            rw [← hres]
                                            have hv_eq : isValidValueHOLExact P0.toExact .local
                                                handlerVar exn =
                                                isValidValueBState (bstHOL s) .local
                                                  handlerVar exn := by
                                              rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq]
                                              rw [isValidValueBst]
                                              dsimp only [P0]
                                              rw [bstHOL_setClock]
                                            have hcondF : (shapeEqHOL (shapeOfHOLExact exn) sh &&
                                                isValidValueHOLExact P0.toExact .local
                                                  handlerVar exn) = false := by
                                              rw [hv_eq]
                                              cases hb : shapeEqHOL (shapeOfHOLExact exn) sh
                                              all_goals
                                                cases hv : isValidValueBState (bstHOL s) .local
                                                    handlerVar exn
                                              all_goals simp_all
                                            have hslP : P0.eshapes.lookup eid = some sh := by
                                              simpa only [P0, bstHOL] using hsl
                                            have hcall := evalCallStep P0
                                              (some (kindOpt, some
                                                (handlerId, handlerVar, handlerProgram)))
                                              functionName arguments args calleeProgram
                                              newLocals returnShape
                                              (some (.exception eid exn)) u1
                                              hArgsP0 hLookP0 hclockP0
                                              (hEntry0.symm ▸ hEval1)
                                            refine ⟨k1 + 1, u1,
                                              ?_, by rw [hbst1, ht], by simp⟩
                                            rw [show ({ s with clock := k1 + 1 } :
                                                  PanSemStateFiniteExact width σ) = P0 from rfl,
                                                hcall]
                                            dsimp only
                                            rw [ite_eq_left he, hslP]
                                            dsimp only
                                            rw [ite_eq_right (by simp [hcondF])]
                                    · have hefalse : ¬ (eid = handlerId) := he
                                      rw [ite_eq_right hefalse] at hK1
                                      have hp : (some (.exception eid exn),
                                          emptyLocalsBState tbCal) = (res, t) := by
                                        have hinj := ltreeRetEqPayload
                                          (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                        cases hinj
                                        rfl
                                      obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                      rw [← hres]
                                      have hcall := evalCallStep P0
                                        (some (kindOpt, some
                                          (handlerId, handlerVar, handlerProgram)))
                                        functionName arguments args calleeProgram
                                        newLocals returnShape
                                        (some (.exception eid exn)) u1
                                        hArgsP0 hLookP0 hclockP0
                                        (hEntry0.symm ▸ hEval1)
                                      refine ⟨k1 + 1, emptyLocalsHOLFinite u1,
                                        ?_, by rw [bstHOL_emptyLocals, hbst1, ht], by simp⟩
                                      rw [show ({ s with clock := k1 + 1 } :
                                            PanSemStateFiniteExact width σ) = P0 from rfl,
                                          hcall]
                                      dsimp only
                                      rw [ite_eq_right hefalse]
        | decCall resultVariable shape functionName arguments continuation =>
            rw [holMrecDecCall resultVariable shape functionName arguments continuation
              (bstHOL s)] at h
            simp only [holMapMEvalClassical] at h
            cases hm : arguments.mapM (fun e => @evalBStateHOLFinite width _ (bstHOL s)
                (fun address => Classical.propDecidable
                  ((bstHOL s).memaddrs address)) e) with
            | none =>
                simp only [hm] at h
                exact False.elim (ltreeRetNeSucc fs _ _ m h)
            | some args =>
                simp only [hm] at h
                cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL (bstHOL s).code
                    functionName args with
                | none =>
                    simp only [hl] at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | some entry =>
                    obtain ⟨calleeProgram, newLocals, returnShape⟩ := entry
                    simp only [hl] at h
                    obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                      ltreeTauBindSplit (fs := fs)
                        (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram { bstHOL s with locals := newLocals })
                        (K := fun a => holMrec hProgStep
                          (hHandleDecCallRet resultVariable shape continuation
                            returnShape (bstHOL s) a)) h
                    obtain ⟨y, hy⟩ := holNondivINR fs calleeProgram
                      { bstHOL s with locals := newLocals } n' r' hT
                    rw [hy] at hT hK
                    rcases y with ⟨resCal, tbCal⟩
                    let scal := callEntryStateHOLFinite s newLocals
                    have hT' : holLtree (γ := PanItreePayload width)
                        (scal.ffi.oracle, scal.ffi.ffiState)
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram (bstHOL scal)) =
                        (tau^[n']) (ret (.inr (resCal, tbCal))) := by
                      have hffiScal : (scal.ffi.oracle, scal.ffi.ffiState) = fs := by
                        dsimp only [scal, callEntryStateHOLFinite, fs]
                      have hbstScal : bstHOL scal =
                          { bstHOL s with locals := newLocals } :=
                        bstHOL_callEntry s newLocals
                      rw [hffiScal, hbstScal]
                      exact hT
                    have hlt1 : n' < m + 1 := by omega
                    obtain ⟨k1, u1, hEval1, hbst1, hnt1⟩ :=
                      ih n' hlt1 scal calleeProgram resCal tbCal hT'
                    have hfs1 : (u1.ffi.oracle, u1.ffi.ffiState) =
                        (fs.1, (holCompFfi fs
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            calleeProgram (bstHOL scal))).2) := by
                      apply evalFstEndpoint fs calleeProgram scal n' (resCal, tbCal)
                        k1 resCal u1 hT' hEval1 hnt1
                      rfl
                    have hK1 : holLtree (γ := PanItreePayload width)
                        (u1.ffi.oracle, u1.ffi.ffiState)
                        (holMrec hProgStep
                          (hHandleDecCallRet (ζ := HolFfiOutcome ⊕ List (BitVec 8))
                            resultVariable shape continuation returnShape (bstHOL s)
                            (.inr (resCal, tbCal)))) =
                        (tau^[n'']) (ret (.inr (res, t))) := by
                      rw [hfs1]
                      exact hK
                    rw [holMrecHandleDecCallRetLemma resultVariable shape continuation
                      returnShape (bstHOL s) (.inr (resCal, tbCal))] at hK1
                    have hArgsBase : s.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (s.memaddrs a))
                        arguments = some args :=
                      evalListBaseClassical s arguments args hm
                    have hlFin : PanSemStateFiniteExact.lookupCodeHOLFinite
                        ((bstHOL s).code.lookup) functionName args =
                        some (calleeProgram, newLocals, returnShape) := hl
                    let P0 : PanSemStateFiniteExact width σ := { s with clock := k1 + 1 }
                    have hArgsP0 : P0.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (P0.memaddrs a))
                        arguments = some args := by
                      dsimp only [P0]
                      exact evalListShift s (k1 + 1) arguments args hArgsBase
                    have hLookP0 : PanSemStateFiniteExact.lookupCodeHOLFinite
                        (P0.code.lookup) functionName args =
                        some (calleeProgram, newLocals, returnShape) := by
                      dsimp only [P0]
                      simpa only [bstHOL] using hlFin
                    have hclockP0 : P0.clock ≠ 0 := by
                      dsimp only [P0]
                      omega
                    have hEntry0 : callEntryStateHOLFinite P0 newLocals =
                        ({ scal with clock := k1 } :
                          PanSemStateFiniteExact width σ) := by
                      rfl
                    cases resCal with
                    | none =>
                        dsimp only at hK1
                        have hp : (some .error, tbCal) = (res, t) := by
                          have hinj := ltreeRetEqPayload
                            (u1.ffi.oracle, u1.ffi.ffiState) hK1
                          cases hinj
                          rfl
                        obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                        rw [← hres]
                        have hcall := evalDecCallStep P0 resultVariable shape
                          functionName arguments continuation args calleeProgram
                          newLocals returnShape none u1 hArgsP0 hLookP0 hclockP0
                          (hEntry0.symm ▸ hEval1)
                        refine ⟨k1 + 1, u1, ?_, by rw [hbst1, ht], by simp⟩
                        rw [show ({ s with clock := k1 + 1 } :
                              PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                    | some r =>
                        cases r with
                        | «break» =>
                            dsimp only at hK1
                            have hp : (some .error, tbCal) = (res, t) := by
                              have hinj := ltreeRetEqPayload
                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                              cases hinj
                              rfl
                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                            rw [← hres]
                            have hcall := evalDecCallStep P0 resultVariable shape
                              functionName arguments continuation args calleeProgram
                              newLocals returnShape (some .break) u1 hArgsP0 hLookP0
                              hclockP0 (hEntry0.symm ▸ hEval1)
                            refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                            · rw [show ({ s with clock := k1 + 1 } :
                                  PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                            · rw [hbst1, ht]
                            · simp
                        | «continue» =>
                            dsimp only at hK1
                            have hp : (some .error, tbCal) = (res, t) := by
                              have hinj := ltreeRetEqPayload
                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                              cases hinj
                              rfl
                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                            rw [← hres]
                            have hcall := evalDecCallStep P0 resultVariable shape
                              functionName arguments continuation args calleeProgram
                              newLocals returnShape (some .continue) u1 hArgsP0 hLookP0
                              hclockP0 (hEntry0.symm ▸ hEval1)
                            refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                            · rw [show ({ s with clock := k1 + 1 } :
                                  PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                            · rw [hbst1, ht]
                            · simp
                        | timeOut =>
                            exact absurd rfl hnt1
                        | error =>
                            dsimp only at hK1
                            have hp : (some .error, emptyLocalsBState tbCal) = (res, t) := by
                              have hinj := ltreeRetEqPayload
                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                              cases hinj
                              rfl
                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                            rw [← hres]
                            have hcall := evalDecCallStep P0 resultVariable shape
                              functionName arguments continuation args calleeProgram
                              newLocals returnShape (some .error) u1 hArgsP0 hLookP0
                              hclockP0 (hEntry0.symm ▸ hEval1)
                            refine ⟨k1 + 1, emptyLocalsHOLFinite u1, ?_, ?_, ?_⟩
                            · rw [show ({ s with clock := k1 + 1 } :
                                  PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                            · rw [bstHOL_emptyLocals, hbst1, ht]
                            · simp
                        | finalFfi fe =>
                            dsimp only at hK1
                            have hp : (some (.finalFfi fe), emptyLocalsBState tbCal) =
                                (res, t) := by
                              have hinj := ltreeRetEqPayload
                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                              cases hinj
                              rfl
                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                            rw [← hres]
                            have hcall := evalDecCallStep P0 resultVariable shape
                              functionName arguments continuation args calleeProgram
                              newLocals returnShape (some (.finalFfi fe)) u1 hArgsP0
                              hLookP0 hclockP0 (hEntry0.symm ▸ hEval1)
                            refine ⟨k1 + 1, emptyLocalsHOLFinite u1, ?_, ?_, ?_⟩
                            · rw [show ({ s with clock := k1 + 1 } :
                                  PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                            · rw [bstHOL_emptyLocals, hbst1, ht]
                            · simp
                        | exception eid exn =>
                            dsimp only at hK1
                            have hp : (some (.exception eid exn),
                                emptyLocalsBState tbCal) = (res, t) := by
                              have hinj := ltreeRetEqPayload
                                (u1.ffi.oracle, u1.ffi.ffiState) hK1
                              cases hinj
                              rfl
                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                            rw [← hres]
                            have hcall := evalDecCallStep P0 resultVariable shape
                              functionName arguments continuation args calleeProgram
                              newLocals returnShape (some (.exception eid exn)) u1
                              hArgsP0 hLookP0 hclockP0 (hEntry0.symm ▸ hEval1)
                            refine ⟨k1 + 1, emptyLocalsHOLFinite u1, ?_, ?_, ?_⟩
                            · rw [show ({ s with clock := k1 + 1 } :
                                  PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                            · rw [bstHOL_emptyLocals, hbst1, ht]
                            · simp
                        | returned value =>
                            dsimp only at hK1
                            by_cases hcond :
                                shapeEqHOL (shapeOfHOLExact value) shape = true ∧
                                  shapeEqHOL (shapeOfHOLExact value) returnShape = true
                            · rw [ite_eq_left hcond] at hK1
                              cases n'' with
                              | zero =>
                                  rw [Function.iterate_zero_apply,
                                    holLtreeTau] at hK1
                                  exact absurd hK1 (holRetNeTau _ _).symm
                              | succ m2 =>
                                  rw [Function.iterate_succ_apply',
                                    holLtreeTau] at hK1
                                  have hbindC := tau_inj_eq hK1
                                  let hstateC := setVarHOLFinite resultVariable value
                                    { u1 with locals := s.locals }
                                  let Kh : PanItreePayload width → HolPtree width :=
                                    fun a => holMrec hProgStep
                                      (ret (.inr (match a with
                                        | .inl _ => (some .error, tbCal)
                                        | .inr (result, state'') =>
                                            (result, { state'' with
                                              locals := resVarHOLFinite state''.locals
                                                (resultVariable,
                                                  (bstHOL s).locals.lookup
                                                    resultVariable) }))))
                                  obtain ⟨nC, rC, nKC, hTC, hKC, hsumC⟩ :=
                                    ltreeBindSplit
                                      (fs := (u1.ffi.oracle, u1.ffi.ffiState))
                                      (T := hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        continuation
                                        (setVarBState resultVariable value
                                          { tbCal with locals := (bstHOL s).locals }))
                                      (K := Kh) hbindC
                                  obtain ⟨yC, hyC⟩ := holNondivINR
                                    (u1.ffi.oracle, u1.ffi.ffiState)
                                    continuation
                                    (setVarBState resultVariable value
                                      { tbCal with locals := (bstHOL s).locals })
                                    nC rC hTC
                                  rw [hyC] at hTC hKC
                                  rcases yC with ⟨resC, tbC⟩
                                  have hbstateC : bstHOL hstateC =
                                      setVarBState resultVariable value
                                        { tbCal with locals := (bstHOL s).locals } := by
                                    dsimp only [hstateC]
                                    rw [bstHOL_setVar, bstHOL_setLocals, hbst1]
                                    have hloc : s.locals = (bstHOL s).locals := rfl
                                    rw [hloc]
                                  have hffiC : (hstateC.ffi.oracle, hstateC.ffi.ffiState) =
                                      (u1.ffi.oracle, u1.ffi.ffiState) := rfl
                                  have hTC' : holLtree
                                      (γ := PanItreePayload width)
                                      (hstateC.ffi.oracle, hstateC.ffi.ffiState)
                                      (hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        continuation (bstHOL hstateC)) =
                                      (tau^[nC]) (ret (.inr (resC, tbC))) := by
                                    rw [hffiC, hbstateC]
                                    exact hTC
                                  have hltC : nC < m + 1 := by omega
                                  obtain ⟨kC, uC, hEvalC, hbstC, hntC⟩ :=
                                    ih nC hltC hstateC continuation resC tbC hTC'
                                  have hKC' := hKC
                                  dsimp only [Kh] at hKC'
                                  simp only [holMrec_simps_ret] at hKC'
                                  have hpKC : (resC, { tbC with
                                      locals := resVarHOLFinite tbC.locals
                                        (resultVariable,
                                          (bstHOL s).locals.lookup resultVariable) }) =
                                      (res, t) := by
                                    have hinj := ltreeRetEqPayload
                                      (u1.ffi.oracle, u1.ffi.ffiState) hKC'
                                    cases hinj
                                    rfl
                                  obtain ⟨hresC, htC⟩ := Prod.mk.inj hpKC
                                  rw [hresC] at hEvalC hntC
                                  let C : Nat := max 0 (kC - u1.clock)
                                  have hC : kC - u1.clock ≤ C := le_max_right _ _
                                  have hkCD :
                                      kC + (u1.clock + C - kC) = u1.clock + C := by
                                    omega
                                  have hCalShift := evalAddClockEq calleeProgram
                                    { scal with clock := k1 }
                                    (some (.returned value)) u1 C ⟨hEval1, hnt1⟩
                                  have hContShift := evalAddClockEq continuation
                                    { hstateC with clock := kC } res uC
                                    (u1.clock + C - kC) ⟨hEvalC, hntC⟩
                                  rw [hkCD] at hContShift
                                  let P : PanSemStateFiniteExact width σ :=
                                    { s with clock := k1 + C + 1 }
                                  have hArgsP : P.evalListHOLFinite
                                      (h := fun a => Classical.propDecidable
                                        (P.memaddrs a)) arguments = some args := by
                                    dsimp only [P]
                                    exact evalListShift s (k1 + C + 1) arguments args
                                      hArgsBase
                                  have hLookP : PanSemStateFiniteExact.lookupCodeHOLFinite
                                      (P.code.lookup) functionName args =
                                      some (calleeProgram, newLocals, returnShape) := by
                                    dsimp only [P]
                                    simpa only [bstHOL] using hlFin
                                  have hclockP : P.clock ≠ 0 := by
                                    dsimp only [P]
                                    omega
                                  have hpc : k1 + C + 1 - 1 = k1 + C := by omega
                                  have hEntryP : callEntryStateHOLFinite P newLocals =
                                      ({ scal with clock := k1 + C } :
                                        PanSemStateFiniteExact width σ) := by
                                    dsimp only [P, scal, callEntryStateHOLFinite]
                                    rw [hpc]
                                  have hEvalEntry : evaluateHOLFiniteState
                                      (callEntryStateHOLFinite P newLocals)
                                      calleeProgram =
                                      (some (.returned value),
                                        { u1 with clock := u1.clock + C }) := by
                                    rw [hEntryP]
                                    exact hCalShift
                                  have hcall := evalDecCallStep P resultVariable shape
                                    functionName arguments continuation args calleeProgram
                                    newLocals returnShape (some (.returned value))
                                    ({ u1 with clock := u1.clock + C })
                                    hArgsP hLookP hclockP hEvalEntry
                                  have hcondP :
                                      (shapeEqHOL (shapeOfHOLExact value) shape &&
                                        shapeEqHOL (shapeOfHOLExact value) returnShape) =
                                        true := by
                                    simp [hcond.1, hcond.2]
                                  have hstateCEq : setVarHOLFinite resultVariable value
                                      { { u1 with clock := u1.clock + C } with
                                        locals := P.locals } =
                                      { hstateC with clock := u1.clock + C } := by
                                    dsimp only [P, hstateC, setVarHOLFinite]
                                  refine ⟨k1 + C + 1,
                                    { uC with
                                      clock := uC.clock + (u1.clock + C - kC),
                                      locals := HolFiniteMapExact.resVarEq uC.locals
                                        (resultVariable, P.locals.lookup resultVariable) },
                                    ?_, ?_, hntC⟩
                                  · rw [show ({ s with clock := k1 + C + 1 } :
                                        PanSemStateFiniteExact width σ) = P from rfl,
                                      hcall]
                                    dsimp only
                                    rw [ite_eq_left hcondP, hstateCEq]
                                    simp only [hContShift]
                                  · change bstHOL ({ uC with
                                        locals := HolFiniteMapExact.resVarEq uC.locals
                                          (resultVariable, P.locals.lookup resultVariable) } :
                                        PanSemStateFiniteExact width σ) = t
                                    rw [bstHOL_resVar, hbstC]
                                    have hloc : uC.locals = tbC.locals := by
                                      rw [← hbstC]
                                      rfl
                                    rw [hloc]
                                    rw [show P.locals = (bstHOL s).locals from rfl]
                                    exact htC
                            · have hnot : ¬ (shapeEqHOL (shapeOfHOLExact value) shape =
                                  true ∧ shapeEqHOL (shapeOfHOLExact value) returnShape =
                                  true) := by
                                exact hcond
                              rw [ite_eq_right hnot] at hK1
                              have hp : (some .error, tbCal) = (res, t) := by
                                have hinj := ltreeRetEqPayload
                                  (u1.ffi.oracle, u1.ffi.ffiState) hK1
                                cases hinj
                                rfl
                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                              rw [← hres]
                              have hcondF :
                                  (shapeEqHOL (shapeOfHOLExact value) shape &&
                                    shapeEqHOL (shapeOfHOLExact value) returnShape) =
                                    false := by
                                cases hb : shapeEqHOL (shapeOfHOLExact value) shape
                                all_goals
                                  cases hc : shapeEqHOL (shapeOfHOLExact value) returnShape
                                all_goals simp_all
                              have hcall := evalDecCallStep P0 resultVariable shape
                                functionName arguments continuation args calleeProgram
                                newLocals returnShape (some (.returned value)) u1
                                hArgsP0 hLookP0 hclockP0 (hEntry0.symm ▸ hEval1)
                              refine ⟨k1 + 1, u1, ?_, ?_, ?_⟩
                              · rw [show ({ s with clock := k1 + 1 } :
                                    PanSemStateFiniteExact width σ) = P0 from rfl, hcall]
                                simp only [hcondF, Bool.false_eq_true, ite_false]
                              · rw [hbst1, ht]
                              · simp
        | extCall functionName configuration configurationLength array arrayLength =>
            rw [holMrecExtCall functionName configuration configurationLength array arrayLength
              (bstHOL s)] at h
            cases ha1 : evalBStateHOLFinite (bstHOL s) configuration with
            | none =>
                simp only [ha1] at h
                exact False.elim (ltreeRetNeSucc fs _ _ m h)
            | some av1 =>
                simp only [ha1] at h
                cases av1 with
                | val wv1 =>
                    cases wv1 with
                    | word configurationAddress =>
                    cases ha2 : evalBStateHOLFinite (bstHOL s) configurationLength with
                    | none =>
                        simp only [ha2] at h
                        exact False.elim (ltreeRetNeSucc fs _ _ m h)
                    | some av2 =>
                        simp only [ha2] at h
                        cases av2 with
                        | val wv2 =>
                            cases wv2 with
                            | word configurationSize =>
                            cases ha3 : evalBStateHOLFinite (bstHOL s) array with
                            | none =>
                                simp only [ha3] at h
                                exact False.elim (ltreeRetNeSucc fs _ _ m h)
                            | some av3 =>
                                simp only [ha3] at h
                                cases av3 with
                                | val wv3 =>
                                    cases wv3 with
                                    | word arrayAddress =>
                                    cases ha4 : evalBStateHOLFinite (bstHOL s) arrayLength with
                                    | none =>
                                        simp only [ha4] at h
                                        exact False.elim (ltreeRetNeSucc fs _ _ m h)
                                    | some av4 =>
                                        simp only [ha4] at h
                                        cases av4 with
                                        | val wv4 =>
                                            cases wv4 with
                                            | word arraySize =>
                                            cases hr1 :
                                                readBytearrayWordHOL (byteWidth := 8)
                                                  configurationAddress
                                                  configurationSize.toNat
                                                  (@panMemLoadByteWord8HOL width _ (bstHOL s).memory
                                                    (bstHOL s).memaddrs
                                                    (fun a => Classical.propDecidable
                                                      ((bstHOL s).memaddrs a))
                                                    (bstHOL s).be) with
                                            | none =>
                                                simp only [hr1] at h
                                                exact False.elim (ltreeRetNeSucc fs _ _ m h)
                                            | some configurationBytes =>
                                              cases hr2 :
                                                  readBytearrayWordHOL (byteWidth := 8)
                                                    arrayAddress arraySize.toNat
                                                    (@panMemLoadByteWord8HOL width _
                                                      (bstHOL s).memory (bstHOL s).memaddrs
                                                      (fun a => Classical.propDecidable
                                                        ((bstHOL s).memaddrs a))
                                                      (bstHOL s).be) with
                                              | none =>
                                                  simp only [hr1, hr2] at h
                                                  exact False.elim (ltreeRetNeSucc fs _ _ m h)
                                              | some arrayBytes =>
                                                  simp only [hr1, hr2] at h
                                                  by_cases hfn : functionName.explode ≠ []
                                                  · rw [ite_eq_left hfn] at h
                                                    let st0 :
                                                        PanSemStateFiniteExact width σ :=
                                                      { s with clock := 0 }
                                                    have hb0 : bstHOL st0 = bstHOL s := by
                                                      dsimp only [st0]
                                                      exact bstHOL_setClock s 0
                                                    have haddr :
                                                        @PanSemStateFiniteExact.evalHOLFinite
                                                          width σ _ st0
                                                          (fun address =>
                                                            Classical.propDecidable
                                                              (st0.memaddrs address))
                                                          configuration =
                                                          some (.val
                                                            (.word configurationAddress)) :=
                                                      evalGuardAtClock s 0 configuration
                                                        (.val (.word configurationAddress)) ha1
                                                    have hlen1 :
                                                        @PanSemStateFiniteExact.evalHOLFinite
                                                          width σ _ st0
                                                          (fun address =>
                                                            Classical.propDecidable
                                                              (st0.memaddrs address))
                                                          configurationLength =
                                                          some (.val
                                                            (.word configurationSize)) :=
                                                      evalGuardAtClock s 0 configurationLength
                                                        (.val (.word configurationSize)) ha2
                                                    have harr :
                                                        @PanSemStateFiniteExact.evalHOLFinite
                                                          width σ _ st0
                                                          (fun address =>
                                                            Classical.propDecidable
                                                              (st0.memaddrs address))
                                                          array =
                                                          some (.val (.word arrayAddress)) :=
                                                      evalGuardAtClock s 0 array
                                                        (.val (.word arrayAddress)) ha3
                                                    have hlen2 :
                                                        @PanSemStateFiniteExact.evalHOLFinite
                                                          width σ _ st0
                                                          (fun address =>
                                                            Classical.propDecidable
                                                              (st0.memaddrs address))
                                                          arrayLength =
                                                          some (.val (.word arraySize)) :=
                                                      evalGuardAtClock s 0 arrayLength
                                                        (.val (.word arraySize)) ha4
                                                    have hread1 :
                                                        readBytearrayWordHOL
                                                          (byteWidth := 8)
                                                          configurationAddress
                                                          configurationSize.toNat
                                                          (@panMemLoadByteWord8HOL width _
                                                            st0.memory st0.memaddrs
                                                            (fun a =>
                                                              Classical.propDecidable
                                                                (st0.memaddrs a))
                                                            st0.be) =
                                                        some configurationBytes := by
                                                      exact hr1
                                                    have hread2 :
                                                        readBytearrayWordHOL
                                                          (byteWidth := 8) arrayAddress
                                                          arraySize.toNat
                                                          (@panMemLoadByteWord8HOL width _
                                                            st0.memory st0.memaddrs
                                                            (fun a =>
                                                              Classical.propDecidable
                                                                (st0.memaddrs a))
                                                            st0.be) =
                                                        some arrayBytes := by
                                                      exact hr2
                                                    have hfn' : functionName.explode ≠ [] := hfn
                                                    have hneStr : (functionName ≠
                                                        MlString.implode []) := by
                                                      intro hh
                                                      apply hfn'
                                                      rw [hh]
                                                      exact MlString.explode_implode []
                                                    have hne : HolFfiName.extCall functionName ≠
                                        HolFfiName.extCall (MlString.implode
                                            []) := by
                                                      intro hh
                                                      injection hh with hstr
                                                      exact hneStr hstr
                                                    rw [holLtreeVis] at h
                                                    cases hor : (s.ffi.oracle
    (HolFfiName.extCall functionName)
    s.ffi.ffiState configurationBytes arrayBytes) with
                                                    | ret fs' ws' =>
                                                        simp only [hor] at h
                                                        have hor0 : (st0.ffi.oracle
                                                            (HolFfiName.extCall functionName)
                                                            st0.ffi.ffiState configurationBytes
                                                            arrayBytes) =
                                                            HolOracleResult.ret fs' ws' := by
                                                                simpa only [st0] using hor
                                                        by_cases hlen : (arrayBytes.length =
  ws'.length)
                                                        · rw [ite_eq_left hlen] at h
                                                          have hcont := tau_inj_eq h
                                                          simp only [holMrec_simps_ret] at hcont
                                                          have hlen2' : (ws'.length =
                                                            arrayBytes.length) := hlen.symm
                                                          rw [ite_eq_left hlen2'] at hcont
                                                          have hpL := payloadOfVisCont
                                                            (s.ffi.oracle, fs')
                                                            (.inr (none,
  { bstHOL s with memory :=
      (@panWriteBytearrayWord8HOL width _ arrayAddress ws'
        (bstHOL s).memory (bstHOL s).memaddrs
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
        (bstHOL s).be) }))
                                                                  m res t hcont
                                                          injection hpL with hp
                                                          obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                                          refine ⟨0, (evaluateHOLFiniteState st0
                                                            (.extCall functionName
  configuration configurationLength
  array arrayLength)).2,
                                                            ?_, ?_, ?_⟩
                                                          · apply Prod.ext
                                                            · change (evaluateHOLFiniteState st0
                                                                (.extCall functionName
  configuration configurationLength
  array arrayLength)).1 = res
                                                              rw [← hres]
                                                              rw [
  evaluateHOLFiniteState_extCall_source]
                                                              simp only [haddr, hlen1,
  harr, hlen2, hread1, hread2,
  callFFIHOL,
                                                                hlen.symm, ite_true,
  hor0, ite_eq_right hne]
                                                            · rfl
                                                          ·
                                                            rw [
  evaluateHOLFiniteState_extCall_source]
                                                            simp only [haddr, hlen1,
  harr, hlen2, hread1, hread2,
  callFFIHOL,
                                                              hlen.symm, ite_true,
  hor0, ite_eq_right hne]
                                                            rw [ofExact_update_memory_ffi_any,
                                                              bstHOL_setMemoryFfi, hb0]
                                                            exact ht
                                                          · rw [← hres]
                                                            simp
                                                        · rw [ite_eq_right hlen] at h
                                                          have hlen' : (¬ ws'.length =
                                                            arrayBytes.length) := by
                                                            intro hh
                                                            exact hlen hh.symm
                                                          have hcont := tau_inj_eq h
                                                          simp only [holMrec_simps_ret] at hcont

                                                          have hpL := payloadOfVisCont
                                                            (s.ffi.oracle, s.ffi.ffiState)
                                                            (.inr (some (.finalFfi
  (HolFinalEvent.mk (HolFfiName.extCall functionName)
    configurationBytes arrayBytes HolFfiOutcome.failed)),
  emptyLocalsBState (bstHOL s)))
                                                                  m res t hcont
                                                          injection hpL with hp
                                                          obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                                          refine ⟨0, (evaluateHOLFiniteState st0
                                                            (.extCall functionName
  configuration configurationLength
  array arrayLength)).2,
                                                            ?_, ?_, ?_⟩
                                                          · apply Prod.ext
                                                            · change (evaluateHOLFiniteState st0
                                                                (.extCall functionName
  configuration configurationLength
  array arrayLength)).1 = res
                                                              rw [← hres]
                                                              rw [
  evaluateHOLFiniteState_extCall_source]
                                                              simp only [haddr, hlen1,
  harr, hlen2, hread1, hread2,
  callFFIHOL,
                                                                ite_eq_right hlen', hor0, ite_eq_right hne]
                                                            · rfl
                                                          ·
                                                            rw [
  evaluateHOLFiniteState_extCall_source]
                                                            simp only [haddr, hlen1,
  harr, hlen2, hread1, hread2,
  callFFIHOL,
                                                              ite_eq_right hlen', hor0, ite_eq_right hne]
                                                            rw [bstHOL_emptyLocals, hb0]
                                                            exact ht
                                                          · rw [← hres]
                                                            simp
                                                    | final outcome =>
                                                        simp only [hor] at h
                                                        have hor0 : (st0.ffi.oracle
                                                            (HolFfiName.extCall functionName)
                                                            st0.ffi.ffiState configurationBytes
                                                            arrayBytes) =
                                                            HolOracleResult.final outcome := by
                                                                simpa only [st0] using hor
                                                        have hcont := tau_inj_eq h
                                                        simp only [holMrec_simps_ret] at hcont

                                                        have hpL := payloadOfVisCont
                                                          (s.ffi.oracle, s.ffi.ffiState)
                                                          (.inr (some (.finalFfi
  (HolFinalEvent.mk (HolFfiName.extCall functionName)
    configurationBytes arrayBytes outcome)),
  emptyLocalsBState (bstHOL s)))
                                                                  m res t hcont
                                                        injection hpL with hp
                                                        obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                                        refine ⟨0, (evaluateHOLFiniteState st0
                                                          (.extCall functionName
  configuration configurationLength
  array arrayLength)).2,
                                                          ?_, ?_, ?_⟩
                                                        · apply Prod.ext
                                                          · change (evaluateHOLFiniteState st0
                                                              (.extCall functionName
  configuration configurationLength
  array arrayLength)).1 = res
                                                            rw [← hres]
                                                            rw [
  evaluateHOLFiniteState_extCall_source]
                                                            simp only [haddr, hlen1,
  harr, hlen2, hread1, hread2,
  callFFIHOL,
                                                              hor0, ite_eq_right hne]
                                                          · rfl
                                                        ·
                                                          rw [
  evaluateHOLFiniteState_extCall_source]
                                                          simp only [haddr, hlen1,
  harr, hlen2, hread1, hread2,
  callFFIHOL,
                                                            hor0, ite_eq_right hne]
                                                          rw [bstHOL_emptyLocals, hb0]
                                                          exact ht
                                                        · rw [← hres]
                                                          simp
                                                  · rw [ite_eq_right hfn] at h
                                                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                                        | rStruct _ =>
                                            simp only at h
                                            exact False.elim (ltreeRetNeSucc fs _ _ m h)
                                        | nStruct _ _ =>
                                            simp only at h
                                            exact False.elim (ltreeRetNeSucc fs _ _ m h)
                                | rStruct _ =>
                                    simp only at h
                                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                                | nStruct _ _ =>
                                    simp only at h
                                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                        | rStruct _ =>
                            simp only at h
                            exact False.elim (ltreeRetNeSucc fs _ _ m h)
                        | nStruct _ _ =>
                            simp only at h
                            exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | rStruct _ =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | nStruct _ _ =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | shMemLoad operation kind name address =>
            rw [holMrecShMemLoad operation kind name address (bstHOL s)] at h
            cases ha : evalBStateHOLFinite (bstHOL s) address with
            | none =>
                simp only [ha] at h
                exact False.elim (ltreeRetNeSucc fs _ _ m h)
            | some av =>
                simp only [ha] at h
                cases av with
                | val wv =>
                    cases wv with
                    | word wordAddress =>
                        cases hk : lookupKvarBState kind name (bstHOL s) with
                        | none =>
                            simp only [hk] at h
                            exact False.elim (ltreeRetNeSucc fs _ _ m h)
                        | some kv =>
                            simp only [hk] at h
                            cases kv with
                            | val v =>
                                cases v with
                                | word w =>
                                    dsimp only at h
                                    let st0 : PanSemStateFiniteExact width σ :=
                                      { s with clock := 0 }
                                    have haddr : @PanSemStateFiniteExact.evalHOLFinite
                                        width σ _ st0
                                        (fun address => Classical.propDecidable
                                          (st0.memaddrs address)) address =
                                        some (.val (.word wordAddress)) :=
                                      evalGuardAtClock s 0 address
                                        (.val (.word wordAddress)) ha
                                    have hkv0 : lookupKvarHOLFinite kind name st0 =
                                        some (.val (.word w)) := by
                                      rw [lookupKvarBst]
                                      rw [show (bstHOL st0) = bstHOL s from by
                                        dsimp only [st0]
                                        exact bstHOL_setClock s 0]
                                      exact hk
                                    have hb0 : bstHOL st0 = bstHOL s := by
                                      dsimp only [st0]
                                      exact bstHOL_setClock s 0
                                    have hne : HolFfiName.sharedMem HolShmemOp.mappedRead ≠
                                        HolFfiName.extCall (MlString.implode
                                                        []) := by
                                      decide
                                    by_cases hb : nbOpHOL operation = 0
                                    · rw [ite_eq_left hb] at h
                                      by_cases hm : (bstHOL s).shMemaddrs wordAddress
                                      · rw [ite_eq_left hm] at h
                                        have hm0 : st0.shMemaddrs wordAddress := hm
                                        have hn0 : BitVec.ofNat 8 (nbOpHOL operation) =
                                            (0 : BitVec 8) := by
                                          rw [hb]
                                          decide
                                        rw [show ((0 : BitVec 8)) =
                                            BitVec.ofNat 8 (nbOpHOL operation) from hn0.symm]
                                          at h
                                        rw [holLtreeVis] at h
                                        cases hor : (s.ffi.oracle
    (HolFfiName.sharedMem HolShmemOp.mappedRead)
    s.ffi.ffiState [BitVec.ofNat 8 (nbOpHOL operation)]
    (HolByte.wordToBytes wordAddress false)) with
                                        | ret fs' ws' =>
                                            simp only [hor] at h
                                            have hor0 : st0.ffi.oracle (HolFfiName.sharedMem
                                                            HolShmemOp.mappedRead)
                                                            st0.ffi.ffiState
                                                            [BitVec.ofNat 8 (nbOpHOL operation)]
                                                            (HolByte.wordToBytes wordAddress
                                                              false) =
                                                            HolOracleResult.ret fs' ws' := by
                                                                simpa only [st0] using hor
                                            by_cases hlen : ((HolByte.wordToBytes
  wordAddress false).length = ws'.length)
                                            · rw [ite_eq_left hlen] at h
                                              have hcont := tau_inj_eq h
                                              simp only [holMrec_simps_ret] at hcont
                                              have hlen2 : (ws'.length =
                                                            (HolByte.wordToBytes wordAddress
                                                              false).length) := hlen.symm
                                              rw [ite_eq_left hlen2] at hcont
                                              have hpL := payloadOfVisCont
                                                (s.ffi.oracle, fs')
                                                (.inr (none,
  setKvarBState kind name
    (.val (.word (HolByte.wordOfBytes false 0 ws')))
    (bstHOL s)))
                                                                  m res t hcont
                                              injection hpL with hp
                                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                              refine ⟨0, (evaluateHOLFiniteState st0
                                                (.shMemLoad operation kind name
  address)).2, ?_, ?_, ?_⟩
                                              · apply Prod.ext
                                                · change (evaluateHOLFiniteState st0
                                                    (.shMemLoad operation kind name
  address)).1 = res
                                                  rw [← hres]
                                                  rw [evaluateHOLFiniteState_shMemLoad_source]
                                                  simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                    ite_eq_left hb, ite_eq_left hm0,
  hlen.symm, ite_true, hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                                · rfl
                                              ·
                                                rw [evaluateHOLFiniteState_shMemLoad_source]
                                                simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                  ite_eq_left hb, ite_eq_left hm0,
  hlen.symm, ite_true, hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                                rw [bstHOL_setKvarFfi,
  panWordOfBytesHOL_eq_holByte, hb0]
                                                exact ht
                                              · rw [← hres]
                                                simp
                                            · rw [ite_eq_right hlen] at h
                                              have hlen' : (¬ ws'.length =
                                                            (HolByte.wordToBytes wordAddress
                                                              false).length) := by
                                                            intro hh
                                                            exact hlen hh.symm
                                              have hcont := tau_inj_eq h
                                              simp only [holMrec_simps_ret] at hcont

                                              have hpL := payloadOfVisCont
                                                (s.ffi.oracle, s.ffi.ffiState)
                                                (.inr (some (.finalFfi
  (HolFinalEvent.mk
    (HolFfiName.sharedMem HolShmemOp.mappedRead)
    [BitVec.ofNat 8 (nbOpHOL operation)]
    (HolByte.wordToBytes wordAddress false)
    HolFfiOutcome.failed)),
  emptyLocalsBState (bstHOL s)))
                                                                  m res t hcont
                                              injection hpL with hp
                                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                              refine ⟨0, (evaluateHOLFiniteState st0
                                                (.shMemLoad operation kind name
  address)).2, ?_, ?_, ?_⟩
                                              · apply Prod.ext
                                                · change (evaluateHOLFiniteState st0
                                                    (.shMemLoad operation kind name
  address)).1 = res
                                                  rw [← hres]
                                                  rw [evaluateHOLFiniteState_shMemLoad_source]
                                                  simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                    ite_eq_left hb, ite_eq_left hm0,
  ite_eq_right hlen', hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                                · rfl
                                              ·
                                                rw [evaluateHOLFiniteState_shMemLoad_source]
                                                simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                  ite_eq_left hb, ite_eq_left hm0,
  ite_eq_right hlen', hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                                rw [bstHOL_emptyLocals, hb0]
                                                exact ht
                                              · rw [← hres]
                                                simp
                                        | final outcome =>
                                            simp only [hor] at h
                                            have hor0 : st0.ffi.oracle (HolFfiName.sharedMem
                                                            HolShmemOp.mappedRead)
                                                            st0.ffi.ffiState
                                                            [BitVec.ofNat 8 (nbOpHOL operation)]
                                                            (HolByte.wordToBytes wordAddress
                                                              false) =
                                                            HolOracleResult.final outcome := by
                                                                simpa only [st0] using hor
                                            have hcont := tau_inj_eq h
                                            simp only [holMrec_simps_ret] at hcont

                                            have hpL := payloadOfVisCont
                                              (s.ffi.oracle, s.ffi.ffiState)
                                              (.inr (some (.finalFfi
  (HolFinalEvent.mk
    (HolFfiName.sharedMem HolShmemOp.mappedRead)
    [BitVec.ofNat 8 (nbOpHOL operation)]
    (HolByte.wordToBytes wordAddress false)
    outcome)),
  emptyLocalsBState (bstHOL s)))
                                                                  m res t hcont
                                            injection hpL with hp
                                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                            refine ⟨0, (evaluateHOLFiniteState st0
                                              (.shMemLoad operation kind name
  address)).2, ?_, ?_, ?_⟩
                                            · apply Prod.ext
                                              · change (evaluateHOLFiniteState st0
                                                  (.shMemLoad operation kind name
  address)).1 = res
                                                rw [← hres]
                                                rw [evaluateHOLFiniteState_shMemLoad_source]
                                                simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                  ite_eq_left hb, ite_eq_left hm0,
  hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                              · rfl
                                            ·
                                              rw [evaluateHOLFiniteState_shMemLoad_source]
                                              simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                ite_eq_left hb, ite_eq_left hm0,
  hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                              rw [bstHOL_emptyLocals, hb0]
                                              exact ht
                                            · rw [← hres]
                                              simp
                                      · rw [ite_eq_right hm] at h
                                        exact False.elim (ltreeRetNeSucc fs _ _ m h)
                                    · rw [ite_eq_right hb] at h
                                      by_cases hm : (bstHOL s).shMemaddrs
                                          (panByteAlignHOL wordAddress)
                                      · rw [ite_eq_left hm] at h
                                        have hm0 : st0.shMemaddrs
                                            (panByteAlignHOL wordAddress) := hm
                                        rw [holLtreeVis] at h
                                        cases hor : (s.ffi.oracle
    (HolFfiName.sharedMem HolShmemOp.mappedRead)
    s.ffi.ffiState [BitVec.ofNat 8 (nbOpHOL operation)]
    (HolByte.wordToBytes wordAddress false)) with
                                        | ret fs' ws' =>
                                            simp only [hor] at h
                                            have hor0 : st0.ffi.oracle (HolFfiName.sharedMem
                                                            HolShmemOp.mappedRead)
                                                            st0.ffi.ffiState
                                                            [BitVec.ofNat 8 (nbOpHOL operation)]
                                                            (HolByte.wordToBytes wordAddress
                                                              false) =
                                                            HolOracleResult.ret fs' ws' := by
                                                                simpa only [st0] using hor
                                            by_cases hlen : ((HolByte.wordToBytes
  wordAddress false).length = ws'.length)
                                            · rw [ite_eq_left hlen] at h
                                              have hcont := tau_inj_eq h
                                              simp only [holMrec_simps_ret] at hcont
                                              have hlen2 : (ws'.length =
                                                            (HolByte.wordToBytes wordAddress
                                                              false).length) := hlen.symm
                                              rw [ite_eq_left hlen2] at hcont
                                              have hpL := payloadOfVisCont
                                                (s.ffi.oracle, fs')
                                                (.inr (none,
  setKvarBState kind name
    (.val (.word (HolByte.wordOfBytes false 0 ws')))
    (bstHOL s)))
                                                                  m res t hcont
                                              injection hpL with hp
                                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                              refine ⟨0, (evaluateHOLFiniteState st0
                                                (.shMemLoad operation kind name
  address)).2, ?_, ?_, ?_⟩
                                              · apply Prod.ext
                                                · change (evaluateHOLFiniteState st0
                                                    (.shMemLoad operation kind name
  address)).1 = res
                                                  rw [← hres]
                                                  rw [evaluateHOLFiniteState_shMemLoad_source]
                                                  simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                    ite_eq_right hb, ite_eq_left hm0,
  hlen.symm, ite_true, hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                                · rfl
                                              ·
                                                rw [evaluateHOLFiniteState_shMemLoad_source]
                                                simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                  ite_eq_right hb, ite_eq_left hm0,
  hlen.symm, ite_true, hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                                rw [bstHOL_setKvarFfi,
  panWordOfBytesHOL_eq_holByte, hb0]
                                                exact ht
                                              · rw [← hres]
                                                simp
                                            · rw [ite_eq_right hlen] at h
                                              have hlen' : (¬ ws'.length =
                                                            (HolByte.wordToBytes wordAddress
                                                              false).length) := by
                                                            intro hh
                                                            exact hlen hh.symm
                                              have hcont := tau_inj_eq h
                                              simp only [holMrec_simps_ret] at hcont

                                              have hpL := payloadOfVisCont
                                                (s.ffi.oracle, s.ffi.ffiState)
                                                (.inr (some (.finalFfi
  (HolFinalEvent.mk
    (HolFfiName.sharedMem HolShmemOp.mappedRead)
    [BitVec.ofNat 8 (nbOpHOL operation)]
    (HolByte.wordToBytes wordAddress false)
    HolFfiOutcome.failed)),
  emptyLocalsBState (bstHOL s)))
                                                                  m res t hcont
                                              injection hpL with hp
                                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                              refine ⟨0, (evaluateHOLFiniteState st0
                                                (.shMemLoad operation kind name
  address)).2, ?_, ?_, ?_⟩
                                              · apply Prod.ext
                                                · change (evaluateHOLFiniteState st0
                                                    (.shMemLoad operation kind name
  address)).1 = res
                                                  rw [← hres]
                                                  rw [evaluateHOLFiniteState_shMemLoad_source]
                                                  simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                    ite_eq_right hb, ite_eq_left hm0,
  ite_eq_right hlen', hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                                · rfl
                                              ·
                                                rw [evaluateHOLFiniteState_shMemLoad_source]
                                                simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                  ite_eq_right hb, ite_eq_left hm0,
  ite_eq_right hlen', hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                                rw [bstHOL_emptyLocals, hb0]
                                                exact ht
                                              · rw [← hres]
                                                simp
                                        | final outcome =>
                                            simp only [hor] at h
                                            have hor0 : st0.ffi.oracle (HolFfiName.sharedMem
                                                            HolShmemOp.mappedRead)
                                                            st0.ffi.ffiState
                                                            [BitVec.ofNat 8 (nbOpHOL operation)]
                                                            (HolByte.wordToBytes wordAddress
                                                              false) =
                                                            HolOracleResult.final outcome := by
                                                                simpa only [st0] using hor
                                            have hcont := tau_inj_eq h
                                            simp only [holMrec_simps_ret] at hcont

                                            have hpL := payloadOfVisCont
                                              (s.ffi.oracle, s.ffi.ffiState)
                                              (.inr (some (.finalFfi
  (HolFinalEvent.mk
    (HolFfiName.sharedMem HolShmemOp.mappedRead)
    [BitVec.ofNat 8 (nbOpHOL operation)]
    (HolByte.wordToBytes wordAddress false)
    outcome)),
  emptyLocalsBState (bstHOL s)))
                                                                  m res t hcont
                                            injection hpL with hp
                                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                            refine ⟨0, (evaluateHOLFiniteState st0
                                              (.shMemLoad operation kind name
  address)).2, ?_, ?_, ?_⟩
                                            · apply Prod.ext
                                              · change (evaluateHOLFiniteState st0
                                                  (.shMemLoad operation kind name
  address)).1 = res
                                                rw [← hres]
                                                rw [evaluateHOLFiniteState_shMemLoad_source]
                                                simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                  ite_eq_right hb, ite_eq_left hm0,
  hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                              · rfl
                                            ·
                                              rw [evaluateHOLFiniteState_shMemLoad_source]
                                              simp only [haddr, hkv0,
  shMemLoadHOLFiniteExact, callFFIHOL,
                                                ite_eq_right hb, ite_eq_left hm0,
  hor0, ite_eq_right hne, panWordToBytesHOL_eq_holByte]
                                              rw [bstHOL_emptyLocals, hb0]
                                              exact ht
                                            · rw [← hres]
                                              simp
                                      · rw [ite_eq_right hm] at h
                                        exact False.elim (ltreeRetNeSucc fs _ _ m h)
                            | rStruct _ =>
                                simp only at h
                                exact False.elim (ltreeRetNeSucc fs _ _ m h)
                            | nStruct _ _ =>
                                simp only at h
                                exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | rStruct _ =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | nStruct _ _ =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
        | shMemStore operation address value =>
            rw [holMrecShMemStore operation address value (bstHOL s)] at h
            cases ha : evalBStateHOLFinite (bstHOL s) address with
            | none =>
                simp only [ha] at h
                exact False.elim (ltreeRetNeSucc fs _ _ m h)
            | some av =>
                simp only [ha] at h
                cases av with
                | val wv =>
                    cases wv with
                    | word wordAddress =>
                        cases hv : evalBStateHOLFinite (bstHOL s) value with
                        | none =>
                            simp only [hv] at h
                            exact False.elim (ltreeRetNeSucc fs _ _ m h)
                        | some vv =>
                            simp only [hv] at h
                            cases vv with
                            | val ww =>
                                cases ww with
                                | word wordValue =>
                                    dsimp only at h
                                    let st0 : PanSemStateFiniteExact width σ :=
                                      { s with clock := 0 }
                                    have hb0 : bstHOL st0 = bstHOL s := by
                                      dsimp only [st0]
                                      exact bstHOL_setClock s 0
                                    have haddr : @evalHOLExact width σ _ st0.toExact
                                        (fun address => Classical.propDecidable
                                          (st0.memaddrs address)) address =
                                        some (.val (.word wordAddress)) := by
                                      simpa only [PanSemStateFiniteExact.evalHOLFinite]
                                        using evalGuardAtClock s 0 address
                                          (.val (.word wordAddress)) ha
                                    have hvalue : @evalHOLExact width σ _ st0.toExact
                                        (fun address => Classical.propDecidable
                                          (st0.memaddrs address)) value =
                                        some (.val (.word wordValue)) := by
                                      simpa only [PanSemStateFiniteExact.evalHOLFinite]
                                        using evalGuardAtClock s 0 value
                                          (.val (.word wordValue)) hv
                                    have hne : HolFfiName.sharedMem HolShmemOp.mappedWrite ≠
                                        HolFfiName.extCall (MlString.implode
                                                        []) := by
                                      decide
                                    by_cases hb : nbOpHOL operation = 0
                                    · rw [ite_eq_left hb] at h
                                      by_cases hm : (bstHOL s).shMemaddrs wordAddress
                                      · rw [ite_eq_left hm] at h
                                        have hm0 : st0.shMemaddrs wordAddress := hm
                                        have hn0 : BitVec.ofNat 8 (nbOpHOL operation) =
                                            (0 : BitVec 8) := by
                                          rw [hb]
                                          decide
                                        rw [show ((0 : BitVec 8)) =
                                            BitVec.ofNat 8 (nbOpHOL operation) from hn0.symm]
                                          at h
                                        rw [holLtreeVis] at h
                                        cases hor : (s.ffi.oracle
    (HolFfiName.sharedMem HolShmemOp.mappedWrite)
    s.ffi.ffiState [BitVec.ofNat 8 (nbOpHOL operation)]
    (HolByte.wordToBytes wordValue false ++
      HolByte.wordToBytes wordAddress false)) with
                                        | ret fs' ws' =>
                                            simp only [hor] at h
                                            have hor0 : st0.ffi.oracle (HolFfiName.sharedMem
                                                            HolShmemOp.mappedWrite)
                                                            st0.ffi.ffiState
                                                            [BitVec.ofNat 8 (nbOpHOL operation)]
                                                            (HolByte.wordToBytes wordValue
                                                              false ++ HolByte.wordToBytes
                                                              wordAddress false) =
                                                            HolOracleResult.ret fs' ws' := by
                                                                simpa only [st0] using hor
                                            by_cases hlen : ((HolByte.wordToBytes
  wordValue false ++ HolByte.wordToBytes wordAddress false).length =
  ws'.length)
                                            · rw [ite_eq_left hlen] at h
                                              have hcont := tau_inj_eq h
                                              simp only [holMrec_simps_ret] at hcont
                                              have hlen2 : (ws'.length =
                                                            (HolByte.wordToBytes wordValue
                                                              false ++ HolByte.wordToBytes
                                                              wordAddress false).length) :=
                                                            hlen.symm
                                              rw [ite_eq_left hlen2] at hcont
                                              have hpL := payloadOfVisCont
                                                (s.ffi.oracle, fs')
                                                (.inr (none, bstHOL s))
                                                                  m res t hcont
                                              injection hpL with hp
                                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                              refine ⟨0, (evaluateHOLFiniteState st0
                                                (.shMemStore operation
  address value)).2, ?_, ?_, ?_⟩
                                              · apply Prod.ext
                                                · change (evaluateHOLFiniteState st0
                                                    (.shMemStore operation address value)).1 = res
                                                  rw [← hres]
                                                  rw [evaluateHOLFiniteState_shMemStore]
                                                  simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                    shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                    callFFIHOL, ite_eq_left hb, ite_eq_left hm0,
  hlen.symm, ite_true, hor0, ite_eq_right hne,
                                                    panWordToBytesHOL_eq_holByte]
                                                · rfl
                                              ·
                                                rw [evaluateHOLFiniteState_shMemStore]
                                                simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                  shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                  callFFIHOL, ite_eq_left hb, ite_eq_left hm0,
  hlen.symm, ite_true, hor0, ite_eq_right hne,
                                                  panWordToBytesHOL_eq_holByte]
                                                change bstHOL st0 = t
                                                rw [hb0]
                                                exact ht
                                              · rw [← hres]
                                                simp
                                            · rw [ite_eq_right hlen] at h
                                              have hlen' : (¬ ws'.length =
                                                            (HolByte.wordToBytes wordValue
                                                              false ++ HolByte.wordToBytes
                                                              wordAddress false).length) := by
                                                            intro hh
                                                            exact hlen hh.symm
                                              have hcont := tau_inj_eq h
                                              simp only [holMrec_simps_ret] at hcont

                                              have hpL := payloadOfVisCont
                                                (s.ffi.oracle, s.ffi.ffiState)
                                                (.inr (some (.finalFfi
  (HolFinalEvent.mk
    (HolFfiName.sharedMem HolShmemOp.mappedWrite)
    [BitVec.ofNat 8 (nbOpHOL operation)]
    (HolByte.wordToBytes wordValue false ++
      HolByte.wordToBytes wordAddress false)
    HolFfiOutcome.failed)),
  bstHOL s))
                                                                  m res t hcont
                                              injection hpL with hp
                                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                              refine ⟨0, (evaluateHOLFiniteState st0
                                                (.shMemStore operation
  address value)).2, ?_, ?_, ?_⟩
                                              · apply Prod.ext
                                                · change (evaluateHOLFiniteState st0
                                                    (.shMemStore operation address value)).1 = res
                                                  rw [← hres]
                                                  rw [evaluateHOLFiniteState_shMemStore]
                                                  simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                    shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                    callFFIHOL, ite_eq_left hb, ite_eq_left hm0,
  ite_eq_right hlen', hor0, ite_eq_right hne,
                                                    panWordToBytesHOL_eq_holByte]
                                                · rfl
                                              ·
                                                rw [evaluateHOLFiniteState_shMemStore]
                                                simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                  shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                  callFFIHOL, ite_eq_left hb, ite_eq_left hm0,
  ite_eq_right hlen', hor0, ite_eq_right hne,
                                                  panWordToBytesHOL_eq_holByte]
                                                change bstHOL st0 = t
                                                rw [hb0]
                                                exact ht
                                              · rw [← hres]
                                                simp
                                        | final outcome =>
                                            simp only [hor] at h
                                            have hor0 : st0.ffi.oracle (HolFfiName.sharedMem
                                                            HolShmemOp.mappedWrite)
                                                            st0.ffi.ffiState
                                                            [BitVec.ofNat 8 (nbOpHOL operation)]
                                                            (HolByte.wordToBytes wordValue
                                                              false ++ HolByte.wordToBytes
                                                              wordAddress false) =
                                                            HolOracleResult.final outcome := by
                                                                simpa only [st0] using hor
                                            have hcont := tau_inj_eq h
                                            simp only [holMrec_simps_ret] at hcont

                                            have hpL := payloadOfVisCont
                                              (s.ffi.oracle, s.ffi.ffiState)
                                              (.inr (some (.finalFfi
  (HolFinalEvent.mk
    (HolFfiName.sharedMem HolShmemOp.mappedWrite)
    [BitVec.ofNat 8 (nbOpHOL operation)]
    (HolByte.wordToBytes wordValue false ++
      HolByte.wordToBytes wordAddress false)
    outcome)),
  bstHOL s))
                                                                  m res t hcont
                                            injection hpL with hp
                                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                            refine ⟨0, (evaluateHOLFiniteState st0
                                              (.shMemStore operation
  address value)).2, ?_, ?_, ?_⟩
                                            · apply Prod.ext
                                              · change (evaluateHOLFiniteState st0
                                                  (.shMemStore operation address value)).1 = res
                                                rw [← hres]
                                                rw [evaluateHOLFiniteState_shMemStore]
                                                simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                  shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                  callFFIHOL, ite_eq_left hb, ite_eq_left hm0,
  hor0, ite_eq_right hne,
                                                  panWordToBytesHOL_eq_holByte]
                                              · rfl
                                            ·
                                              rw [evaluateHOLFiniteState_shMemStore]
                                              simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                callFFIHOL, ite_eq_left hb, ite_eq_left hm0,
  hor0, ite_eq_right hne,
                                                panWordToBytesHOL_eq_holByte]
                                              change bstHOL st0 = t
                                              rw [hb0]
                                              exact ht
                                            · rw [← hres]
                                              simp
                                      · rw [ite_eq_right hm] at h
                                        exact False.elim (ltreeRetNeSucc fs _ _ m h)
                                    · rw [ite_eq_right hb] at h
                                      by_cases hm : (bstHOL s).shMemaddrs
                                          (panByteAlignHOL wordAddress)
                                      · rw [ite_eq_left hm] at h
                                        have hm0 : st0.shMemaddrs
                                            (panByteAlignHOL wordAddress) := hm
                                        rw [holLtreeVis] at h
                                        cases hor : (s.ffi.oracle
    (HolFfiName.sharedMem HolShmemOp.mappedWrite)
    s.ffi.ffiState [BitVec.ofNat 8 (nbOpHOL operation)]
    ((HolByte.wordToBytes
      wordValue false).take (nbOpHOL operation) ++
      HolByte.wordToBytes wordAddress false)) with
                                        | ret fs' ws' =>
                                            simp only [hor] at h
                                            have hor0 : st0.ffi.oracle (HolFfiName.sharedMem
                                                            HolShmemOp.mappedWrite)
                                                            st0.ffi.ffiState
                                                            [BitVec.ofNat 8 (nbOpHOL operation)]
                                                            ((HolByte.wordToBytes
                                                              wordValue false).take
                                                              (nbOpHOL operation) ++
                                                              HolByte.wordToBytes
                                                              wordAddress false) =
                                                            HolOracleResult.ret fs' ws' := by
                                                                simpa only [st0] using hor
                                            by_cases hlen : (((HolByte.wordToBytes
  wordValue false).take (nbOpHOL operation) ++
  HolByte.wordToBytes wordAddress false).length = ws'.length)
                                            · rw [ite_eq_left hlen] at h
                                              have hcont := tau_inj_eq h
                                              simp only [holMrec_simps_ret] at hcont
                                              have hlen2 : (ws'.length =
                                                            ((HolByte.wordToBytes
                                                              wordValue false).take
                                                              (nbOpHOL operation) ++
                                                              HolByte.wordToBytes
                                                              wordAddress false).length) :=
                                                            hlen.symm
                                              rw [ite_eq_left hlen2] at hcont
                                              have hpL := payloadOfVisCont
                                                (s.ffi.oracle, fs')
                                                (.inr (none, bstHOL s))
                                                                  m res t hcont
                                              injection hpL with hp
                                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                              refine ⟨0, (evaluateHOLFiniteState st0
                                                (.shMemStore operation
  address value)).2, ?_, ?_, ?_⟩
                                              · apply Prod.ext
                                                · change (evaluateHOLFiniteState st0
                                                    (.shMemStore operation address value)).1 = res
                                                  rw [← hres]
                                                  rw [evaluateHOLFiniteState_shMemStore]
                                                  simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                    shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                    callFFIHOL, ite_eq_right hb, ite_eq_left hm0,
  hlen.symm, ite_true, hor0, ite_eq_right hne,
                                                    panWordToBytesHOL_eq_holByte]
                                                · rfl
                                              ·
                                                rw [evaluateHOLFiniteState_shMemStore]
                                                simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                  shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                  callFFIHOL, ite_eq_right hb, ite_eq_left hm0,
  hlen.symm, ite_true, hor0, ite_eq_right hne,
                                                  panWordToBytesHOL_eq_holByte]
                                                change bstHOL st0 = t
                                                rw [hb0]
                                                exact ht
                                              · rw [← hres]
                                                simp
                                            · rw [ite_eq_right hlen] at h
                                              have hlen' : (¬ ws'.length =
                                                            ((HolByte.wordToBytes
                                                              wordValue false).take
                                                              (nbOpHOL operation) ++
                                                              HolByte.wordToBytes
                                                              wordAddress false).length) := by
                                                            intro hh
                                                            exact hlen hh.symm
                                              have hcont := tau_inj_eq h
                                              simp only [holMrec_simps_ret] at hcont

                                              have hpL := payloadOfVisCont
                                                (s.ffi.oracle, s.ffi.ffiState)
                                                (.inr (some (.finalFfi
                                                  (HolFinalEvent.mk
                                                    (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                                                    [BitVec.ofNat 8 (nbOpHOL operation)]
                                                    ((HolByte.wordToBytes
                                                      wordValue false).take
                                                        (nbOpHOL operation) ++
                                                      HolByte.wordToBytes
                                                        wordAddress false)
                                                    HolFfiOutcome.failed)),
                                                  bstHOL s))
                                                                  m res t hcont
                                              injection hpL with hp
                                              obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                              refine ⟨0, (evaluateHOLFiniteState st0
                                                (.shMemStore operation
  address value)).2, ?_, ?_, ?_⟩
                                              · apply Prod.ext
                                                · change (evaluateHOLFiniteState st0
                                                    (.shMemStore operation address value)).1 = res
                                                  rw [← hres]
                                                  rw [evaluateHOLFiniteState_shMemStore]
                                                  simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                    shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                    callFFIHOL, ite_eq_right hb, ite_eq_left hm0,
  ite_eq_right hlen', hor0, ite_eq_right hne,
                                                    panWordToBytesHOL_eq_holByte]
                                                · rfl
                                              ·
                                                rw [evaluateHOLFiniteState_shMemStore]
                                                simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                  shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                  callFFIHOL, ite_eq_right hb, ite_eq_left hm0,
  ite_eq_right hlen', hor0, ite_eq_right hne,
                                                  panWordToBytesHOL_eq_holByte]
                                                change bstHOL st0 = t
                                                rw [hb0]
                                                exact ht
                                              · rw [← hres]
                                                simp
                                        | final outcome =>
                                            simp only [hor] at h
                                            have hor0 : st0.ffi.oracle (HolFfiName.sharedMem
                                                            HolShmemOp.mappedWrite)
                                                            st0.ffi.ffiState
                                                            [BitVec.ofNat 8 (nbOpHOL operation)]
                                                            ((HolByte.wordToBytes
                                                              wordValue false).take
                                                              (nbOpHOL operation) ++
                                                              HolByte.wordToBytes
                                                              wordAddress false) =
                                                            HolOracleResult.final outcome := by
                                                                simpa only [st0] using hor
                                            have hcont := tau_inj_eq h
                                            simp only [holMrec_simps_ret] at hcont

                                            have hpL := payloadOfVisCont
                                              (s.ffi.oracle, s.ffi.ffiState)
                                              (.inr (some (.finalFfi
                                                (HolFinalEvent.mk
                                                  (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                                                  [BitVec.ofNat 8 (nbOpHOL operation)]
                                                  ((HolByte.wordToBytes
                                                    wordValue false).take
                                                      (nbOpHOL operation) ++
                                                    HolByte.wordToBytes
                                                      wordAddress false)
                                                  outcome)),
                                                bstHOL s))
                                                                  m res t hcont
                                            injection hpL with hp
                                            obtain ⟨hres, ht⟩ := Prod.mk.inj hp
                                            refine ⟨0, (evaluateHOLFiniteState st0
                                              (.shMemStore operation
  address value)).2, ?_, ?_, ?_⟩
                                            · apply Prod.ext
                                              · change (evaluateHOLFiniteState st0
                                                  (.shMemStore operation address value)).1 = res
                                                rw [← hres]
                                                rw [evaluateHOLFiniteState_shMemStore]
                                                simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                  shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                  callFFIHOL, ite_eq_right hb, ite_eq_left hm0,
  hor0, ite_eq_right hne,
                                                  panWordToBytesHOL_eq_holByte]
                                              · rfl
                                            ·
                                              rw [evaluateHOLFiniteState_shMemStore]
                                              simp only [haddr, hvalue,
  shMemStoreClauseHOLFiniteExact,
                                                shMemStoreClauseHOLExact, shMemStoreHOLExact,
                                                callFFIHOL, ite_eq_right hb, ite_eq_left hm0,
  hor0, ite_eq_right hne,
                                                panWordToBytesHOL_eq_holByte]
                                              change bstHOL st0 = t
                                              rw [hb0]
                                              exact ht
                                            · rw [← hres]
                                              simp
                                      · rw [ite_eq_right hm] at h
                                        exact False.elim (ltreeRetNeSucc fs _ _ m h)
                            | rStruct _ =>
                                simp only at h
                                exact False.elim (ltreeRetNeSucc fs _ _ m h)
                            | nStruct _ _ =>
                                simp only at h
                                exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | rStruct _ =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)
                | nStruct _ _ =>
                    simp only at h
                    exact False.elim (ltreeRetNeSucc fs _ _ m h)

/-- HOL `nondiv_imp_evaluate'` (`pan_itreeEquivProofScript.sml:776`): the
    FFI-pair variant of `nondiv_imp_evaluate`. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml"
  "nondiv_imp_evaluate'" 776 (words_as_type_indexed_bitvec)]
theorem holNondivImpEvaluate' {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (n : Nat) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width)
    (h : holLtree (γ := PanItreePayload width) fs
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
          (tau^[n]) (ret (.inr (res, t))) ∧
        fs.1 = s.ffi.oracle ∧ fs.2 = s.ffi.ffiState) :
    ∃ (k : Nat) (t' : PanSemStateFiniteExact width σ),
      evaluateHOLFiniteState { s with clock := k } p = (res, t') ∧
      bstHOL t' = t ∧ res ≠ some .timeOut := by
  rcases h with ⟨hTree, hfs1, hfs2⟩
  have hfs : fs = (s.ffi.oracle, s.ffi.ffiState) := Prod.ext hfs1 hfs2
  rw [hfs] at hTree
  exact holNondivImpEvaluate s p n res t hTree

end Flapjack
