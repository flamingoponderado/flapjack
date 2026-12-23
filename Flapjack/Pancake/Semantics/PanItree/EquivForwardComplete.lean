module

public import Flapjack.Pancake.Semantics.PanItree.EquivForward
public import Flapjack.Pancake.Semantics.PanSem.EvaluateInd

@[expose] public section

/-!
# `pan_itreeEquivProof`: forward-specification assembly

This module completes the `EvalForwardSpec` induction over the functional
evaluator (`evaluateIndHOL`): the `call` and `decCall` arms not present in
`EquivForward.lean`, followed by the assembled theorem for every program.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.Basis.Pure.MlString
open PanSemStateFiniteExact

private theorem isValidValueExact_eq_bstate {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (kind : VarKind) (name : MlS)
    (v : ValueHOL width) :
    isValidValueHOLExact s.toExact kind name v =
      isValidValueBState (bstHOL s) kind name v := by
  rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq, isValidValueBst]

private theorem bstHOL_setKvar' {width : Nat} {σ : Type} [NeZero width]
    (kind : VarKind) (name : MlS) (value : ValueHOL width)
    (s : PanSemStateFiniteExact width σ) :
    bstHOL (setKvarHOLFinite kind name value s) =
      setKvarBState kind name value (bstHOL s) := by
  cases kind
  · rfl
  · rfl

private theorem evalListToBstate {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (arguments : List (ExpHOL width)) :
    s.evalListHOLFinite
        (h := fun address => Classical.propDecidable (s.memaddrs address)) arguments =
      arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e) := by
  rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact]
  exact evalList_bstate_classical s arguments

@[simp]
private theorem ffi_emptyLocalsHOLFinite {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    (emptyLocalsHOLFinite s).ffi = s.ffi := rfl

@[simp]
private theorem ffi_setVarHOLFinite {width : Nat} {σ : Type} [NeZero width]
    (name : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ) :
    (setVarHOLFinite name value s).ffi = s.ffi := rfl

@[simp]
private theorem ffi_setGlobalHOLFinite {width : Nat} {σ : Type} [NeZero width]
    (name : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ) :
    (setGlobalHOLFinite name value s).ffi = s.ffi := rfl

@[simp]
private theorem ffi_setKvarHOLFinite {width : Nat} {σ : Type} [NeZero width]
    (kind : VarKind) (name : MlS) (value : ValueHOL width)
    (s : PanSemStateFiniteExact width σ) :
    (setKvarHOLFinite kind name value s).ffi = s.ffi := by
  cases kind
  · rfl
  · rfl

private theorem evalForward_call {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (callType : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
    (functionName : MlS) (arguments : List (ExpHOL width))
    (s : PanSemStateFiniteExact width σ)
    (ihException : ∀ (args : List (ValueHOL width))
        (v7 : ProgHOL width × HolFiniteMapExact MlS (ValueHOL width) × ShapeHOL)
        (prog : ProgHOL width) (v12 : HolFiniteMapExact MlS (ValueHOL width) × ShapeHOL)
        (newlocals : HolFiniteMapExact MlS (ValueHOL width)) (return_sh : ShapeHOL)
        (eval_prog : Option (PanSemResultExact width) × PanSemStateFiniteExact width σ)
        (v4 : Option (PanSemResultExact width)) (st : PanSemStateFiniteExact width σ)
        (v8 : PanSemResultExact width) (eid : MlS) (exn : ValueHOL width)
        (v : Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width))
        (v1 : Option (VarKind × MlS)) (v2 : Option (MlS × MlS × ProgHOL width))
        (v3 : MlS × MlS × ProgHOL width) (eid' : MlS) (v5 : MlS × ProgHOL width)
        (evar : MlS) (p : ProgHOL width) (sh : ShapeHOL),
      s.evalListHOLFinite
          (h := fun address => Classical.propDecidable (s.memaddrs address))
          arguments = some args ∧
        PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup functionName args =
          some v7 ∧
        v7 = (prog, v12) ∧ v12 = (newlocals, return_sh) ∧ s.clock ≠ 0 ∧
        eval_prog = evaluateHOLFiniteState
          { s.decClockHOLFinite with locals := newlocals } prog ∧
        eval_prog = (v4, st) ∧ v4 = some v8 ∧ v8 = .exception eid exn ∧
        callType = some v ∧ v = (v1, v2) ∧ v2 = some v3 ∧ v3 = (eid', v5) ∧
        v5 = (evar, p) ∧ eid = eid' ∧ s.eshapes.lookup eid = some sh ∧
        shapeOfHOLExact exn = sh ∧
        isValidValueHOLExact s.toExact .local evar exn = true →
      EvalForwardSpec (width := width) (σ := σ) p
        (PanSemStateFiniteExact.setVarHOLFinite evar exn { st with locals := s.locals }))
    (ihBody : ∀ (args : List (ValueHOL width))
        (v7 : ProgHOL width × HolFiniteMapExact MlS (ValueHOL width) × ShapeHOL)
        (prog : ProgHOL width) (v12 : HolFiniteMapExact MlS (ValueHOL width) × ShapeHOL)
        (newlocals : HolFiniteMapExact MlS (ValueHOL width)) (return_sh : ShapeHOL),
      s.evalListHOLFinite
          (h := fun address => Classical.propDecidable (s.memaddrs address))
          arguments = some args ∧
        PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup functionName args =
          some v7 ∧
        v7 = (prog, v12) ∧ v12 = (newlocals, return_sh) ∧ s.clock ≠ 0 →
      EvalForwardSpec (width := width) (σ := σ) prog
        ({ s.decClockHOLFinite with locals := newlocals } :
          PanSemStateFiniteExact width σ)) :
    EvalForwardSpec (width := width) (σ := σ)
      (.call callType functionName arguments : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  have hcodeB : (bstHOL s).code = s.code := rfl
  rw [evaluateHOLFiniteState_call] at hEval
  simp only [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact] at hEval
  rw [evalList_bstate_classical] at hEval
  cases hargs : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e) with
  | none =>
      simp only [hargs] at hEval
      have hres : res = some .error := (Prod.mk.inj hEval).1.symm
      have ht : t = s := (Prod.mk.inj hEval).2.symm
      rw [hres, ht]
      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
      rw [evalTree,
        @holMrecCall width ‹NeZero width› callType functionName arguments (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
      simp only [hargs]
  | some values =>
      simp only [hargs] at hEval
      cases hlook : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup
          functionName values with
      | none =>
          simp only [hlook] at hEval
          have hres : res = some .error := (Prod.mk.inj hEval).1.symm
          have ht : t = s := (Prod.mk.inj hEval).2.symm
          rw [hres, ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecCall width ‹NeZero width› callType functionName arguments (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hargs, lookupCodeCanonicalHOL, hcodeB, hlook]
      | some entry =>
          obtain ⟨body, newlocals, returnShape⟩ := entry
          simp only [hlook] at hEval
          by_cases hk : s.clock = 0
          · rw [ite_eq_left hk] at hEval
            have hres : res = some .timeOut := (Prod.mk.inj hEval).1.symm
            exact absurd hres hnt
          · rw [ite_eq_right hk] at hEval
            obtain ⟨resBody, postState, hbody⟩ :
                ∃ (resBody : Option (PanSemResultExact width))
                  (postState : PanSemStateFiniteExact width σ),
                  evaluateHOLFiniteState (callEntryStateHOLFinite s newlocals) body =
                    (resBody, postState) := ⟨_, _, Prod.mk.eta.symm⟩
            rw [hbody] at hEval
            have hargsS : s.evalListHOLFinite
                (h := fun address => Classical.propDecidable (s.memaddrs address))
                arguments = some values := by
              rw [evalListToBstate s arguments]
              exact hargs
            have hP : EvalForwardSpec (width := width) (σ := σ) body
                (callEntryStateHOLFinite s newlocals) := by
              have h0 := ihBody values (body, newlocals, returnShape) body
                (newlocals, returnShape) newlocals returnShape
                ⟨hargsS, hlook, rfl, rfl, hk⟩
              simpa only [callEntryStateHOLFinite, decClockHOLFinite] using h0
            let K : PanItreePayload width → HolPtree width := fun a =>
              holMrec hProgStep (hHandleCallRet callType returnShape (bstHOL s) a)
            have hTreeEq : evalTree (.call callType functionName arguments) (bstHOL s) =
                tau (holBind
                  (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals))) K) := by
              rw [evalTree,
                @holMrecCall width ‹NeZero width› callType functionName arguments (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
              simp only [hargs, lookupCodeCanonicalHOL, hcodeB, hlook]
              rfl
            cases resBody with
            | none =>
                try dsimp only at hEval
                have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                have ht : t = postState := (Prod.mk.inj hEval).2.symm
                have hNTBody : (none : Option (PanSemResultExact width)) ≠
                    some .timeOut := by
                  intro h
                  cases h
                have hTFBodyEntry : TreeForward (callEntryStateHOLFinite s newlocals)
                    (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                    none postState := hP none postState hbody hNTBody
                have hTFBody : TreeForward s
                    (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                    none postState :=
                  TreeForward_of_ffi_eq (s := callEntryStateHOLFinite s newlocals) (s' := s)
                    (hffi := rfl) hTFBodyEntry
                have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                  have ho := evalOraclePreserved body
                    (callEntryStateHOLFinite s newlocals) none postState hbody
                  simpa [callEntryStateHOLFinite] using ho
                have hKtree : K (.inr (none, bstHOL postState)) =
                    ret (.inr (res, bstHOL t)) := by
                  rw [hres, ht]
                  rw [show K (.inr (none, bstHOL postState)) =
                    holMrec hProgStep (hHandleCallRet callType returnShape (bstHOL s)
                      (.inr (none, bstHOL postState))) from rfl]
                  rw [holMrecHandleCallRetLemma]
                have hKTF : TreeForward postState (K (.inr (none, bstHOL postState))) res t :=
                  TreeForward_of_ret hKtree (by simp [ht])
                have hBind := TreeForward_bind hTFBody hOraBody hKTF
                rw [hTreeEq]
                exact TreeForward_tau hBind
            | some r =>
                try dsimp only at hEval
                cases r with
                | error =>
                    try dsimp only at hEval
                    have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                    have ht : t = emptyLocalsHOLFinite postState :=
                      (Prod.mk.inj hEval).2.symm
                    have hNTBody : (some .error : Option (PanSemResultExact width)) ≠
                        some .timeOut := by
                      intro h
                      cases h
                    have hTFBodyEntry : TreeForward (callEntryStateHOLFinite s newlocals)
                        (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                        (some .error) postState := hP (some .error) postState hbody hNTBody
                    have hTFBody : TreeForward s
                        (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                        (some .error) postState :=
                      TreeForward_of_ffi_eq (s := callEntryStateHOLFinite s newlocals)
                        (s' := s) (hffi := rfl) hTFBodyEntry
                    have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                      have ho := evalOraclePreserved body
                        (callEntryStateHOLFinite s newlocals) (some .error) postState hbody
                      simpa [callEntryStateHOLFinite] using ho
                    have hKtree : K (.inr (some .error, bstHOL postState)) =
                        ret (.inr (res, bstHOL t)) := by
                      rw [hres, ht, bstHOL_emptyLocals]
                      rw [show K (.inr (some .error, bstHOL postState)) =
                        holMrec hProgStep (hHandleCallRet callType returnShape (bstHOL s)
                          (.inr (some .error, bstHOL postState))) from rfl]
                      rw [holMrecHandleCallRetLemma]
                    have hKTF : TreeForward postState
                        (K (.inr (some .error, bstHOL postState))) res t :=
                      TreeForward_of_ret hKtree (by simp [ht])
                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                    rw [hTreeEq]
                    exact TreeForward_tau hBind
                | timeOut =>
                    try dsimp only at hEval
                    have hres : res = some .timeOut :=
                      (Prod.mk.inj hEval).1.symm
                    exact absurd hres hnt
                | «break» =>
                    try dsimp only at hEval
                    have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                    have ht : t = postState := (Prod.mk.inj hEval).2.symm
                    have hNTBody : (some .break : Option (PanSemResultExact width)) ≠
                        some .timeOut := by
                      intro h
                      cases h
                    have hTFBodyEntry : TreeForward (callEntryStateHOLFinite s newlocals)
                        (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                        (some .break) postState :=
                      hP (some .break) postState hbody hNTBody
                    have hTFBody : TreeForward s
                        (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                        (some .break) postState :=
                      TreeForward_of_ffi_eq (s := callEntryStateHOLFinite s newlocals)
                        (s' := s) (hffi := rfl) hTFBodyEntry
                    have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                      have ho := evalOraclePreserved body
                        (callEntryStateHOLFinite s newlocals) (some .break) postState hbody
                      simpa [callEntryStateHOLFinite] using ho
                    have hKtree : K (.inr (some .break, bstHOL postState)) =
                        ret (.inr (res, bstHOL t)) := by
                      rw [hres, ht]
                      rw [show K (.inr (some .break, bstHOL postState)) =
                        holMrec hProgStep (hHandleCallRet callType returnShape (bstHOL s)
                          (.inr (some .break, bstHOL postState))) from rfl]
                      rw [holMrecHandleCallRetLemma]
                    have hKTF : TreeForward postState
                        (K (.inr (some .break, bstHOL postState))) res t :=
                      TreeForward_of_ret hKtree (by simp [ht])
                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                    rw [hTreeEq]
                    exact TreeForward_tau hBind
                | «continue» =>
                    try dsimp only at hEval
                    have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                    have ht : t = postState := (Prod.mk.inj hEval).2.symm
                    have hNTBody : (some .continue : Option (PanSemResultExact width)) ≠
                        some .timeOut := by
                      intro h
                      cases h
                    have hTFBodyEntry : TreeForward (callEntryStateHOLFinite s newlocals)
                        (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                        (some .continue) postState :=
                      hP (some .continue) postState hbody hNTBody
                    have hTFBody : TreeForward s
                        (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                        (some .continue) postState :=
                      TreeForward_of_ffi_eq (s := callEntryStateHOLFinite s newlocals)
                        (s' := s) (hffi := rfl) hTFBodyEntry
                    have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                      have ho := evalOraclePreserved body
                        (callEntryStateHOLFinite s newlocals) (some .continue) postState hbody
                      simpa [callEntryStateHOLFinite] using ho
                    have hKtree : K (.inr (some .continue, bstHOL postState)) =
                        ret (.inr (res, bstHOL t)) := by
                      rw [hres, ht]
                      rw [show K (.inr (some .continue, bstHOL postState)) =
                        holMrec hProgStep (hHandleCallRet callType returnShape (bstHOL s)
                          (.inr (some .continue, bstHOL postState))) from rfl]
                      rw [holMrecHandleCallRetLemma]
                    have hKTF : TreeForward postState
                        (K (.inr (some .continue, bstHOL postState))) res t :=
                      TreeForward_of_ret hKtree (by simp [ht])
                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                    rw [hTreeEq]
                    exact TreeForward_tau hBind
                | returned retv =>
                    try dsimp only at hEval
                    cases hs : shapeEqHOL (shapeOfHOLExact retv) returnShape with
                    | false =>
                        try dsimp only at hEval
                        simp only [hs, Bool.false_eq_true, ite_false] at hEval
                        have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                        have ht : t = postState := (Prod.mk.inj hEval).2.symm
                        have hNTBody :
                            (some (.returned retv) : Option (PanSemResultExact width)) ≠
                              some .timeOut := by
                          intro h
                          cases h
                        have hTFBodyEntry : TreeForward
                            (callEntryStateHOLFinite s newlocals)
                            (evalTree body
                              (bstHOL (callEntryStateHOLFinite s newlocals)))
                            (some (.returned retv)) postState :=
                          hP (some (.returned retv)) postState hbody hNTBody
                        have hTFBody : TreeForward s
                            (evalTree body
                              (bstHOL (callEntryStateHOLFinite s newlocals)))
                            (some (.returned retv)) postState :=
                          TreeForward_of_ffi_eq (s := callEntryStateHOLFinite s newlocals)
                            (s' := s) (hffi := rfl) hTFBodyEntry
                        have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                          have ho := evalOraclePreserved body
                            (callEntryStateHOLFinite s newlocals)
                            (some (.returned retv)) postState hbody
                          simpa [callEntryStateHOLFinite] using ho
                        have hKtree : K (.inr (some (.returned retv), bstHOL postState)) =
                            ret (.inr (res, bstHOL t)) := by
                          rw [hres, ht]
                          rw [show K (.inr (some (.returned retv), bstHOL postState)) =
                            holMrec hProgStep (hHandleCallRet callType returnShape
                              (bstHOL s) (.inr (some (.returned retv),
                                bstHOL postState))) from rfl]
                          rw [holMrecHandleCallRetLemma]
                          simp only [hs, ite_true]
                        have hKTF : TreeForward postState
                            (K (.inr (some (.returned retv), bstHOL postState))) res t :=
                          TreeForward_of_ret hKtree (by simp [ht])
                        have hBind := TreeForward_bind hTFBody hOraBody hKTF
                        rw [hTreeEq]
                        exact TreeForward_tau hBind
                    | true =>
                        try dsimp only at hEval
                        simp only [hs, ite_true] at hEval
                        cases callType with
                        | none =>
                            try dsimp only at hEval
                            have hres : res = some (.returned retv) :=
                              (Prod.mk.inj hEval).1.symm
                            have ht : t = emptyLocalsHOLFinite postState :=
                              (Prod.mk.inj hEval).2.symm
                            have hNTBody :
                                (some (.returned retv) :
                                  Option (PanSemResultExact width)) ≠ some .timeOut := by
                              intro h
                              cases h
                            have hTFBodyEntry : TreeForward
                                (callEntryStateHOLFinite s newlocals)
                                (evalTree body
                                  (bstHOL (callEntryStateHOLFinite s newlocals)))
                                (some (.returned retv)) postState :=
                              hP (some (.returned retv)) postState hbody hNTBody
                            have hTFBody : TreeForward s
                                (evalTree body
                                  (bstHOL (callEntryStateHOLFinite s newlocals)))
                                (some (.returned retv)) postState :=
                              TreeForward_of_ffi_eq
                                (s := callEntryStateHOLFinite s newlocals) (s' := s)
                                (hffi := rfl) hTFBodyEntry
                            have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                              have ho := evalOraclePreserved body
                                (callEntryStateHOLFinite s newlocals)
                                (some (.returned retv)) postState hbody
                              simpa [callEntryStateHOLFinite] using ho
                            have hKtree : K (.inr (some (.returned retv),
                                bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                              rw [hres, ht, bstHOL_emptyLocals]
                              rw [show K (.inr (some (.returned retv),
                                  bstHOL postState)) =
                                holMrec hProgStep
                                  (hHandleCallRet
                                    (none : Option (Option (VarKind × MlS) ×
                                      Option (MlS × MlS × ProgHOL width))) returnShape
                                  (bstHOL s) (.inr (some (.returned retv),
                                    bstHOL postState))) from rfl]
                              rw [holMrecHandleCallRetLemma]
                              simp only [hs, Bool.true_eq_false, ite_false]
                            have hKTF : TreeForward postState
                                (K (.inr (some (.returned retv), bstHOL postState))) res t :=
                              TreeForward_of_ret hKtree (by simp [ht])
                            have hBind := TreeForward_bind hTFBody hOraBody hKTF
                            rw [hTreeEq]
                            exact TreeForward_tau hBind
                        | some inner =>
                            try dsimp only at hEval
                            rcases inner with ⟨kindOpt, handlerOpt⟩
                            cases kindOpt with
                            | none =>
                                try dsimp only at hEval
                                have hres : res = none :=
                                  (Prod.mk.inj hEval).1.symm
                                have ht : t = { postState with locals := s.locals } :=
                                  (Prod.mk.inj hEval).2.symm
                                have hNTBody :
                                    (some (.returned retv) :
                                      Option (PanSemResultExact width)) ≠
                                      some .timeOut := by
                                  intro h
                                  cases h
                                have hTFBodyEntry : TreeForward
                                    (callEntryStateHOLFinite s newlocals)
                                    (evalTree body
                                      (bstHOL (callEntryStateHOLFinite s newlocals)))
                                    (some (.returned retv)) postState :=
                                  hP (some (.returned retv)) postState hbody hNTBody
                                have hTFBody : TreeForward s
                                    (evalTree body
                                      (bstHOL (callEntryStateHOLFinite s newlocals)))
                                    (some (.returned retv)) postState :=
                                  TreeForward_of_ffi_eq
                                    (s := callEntryStateHOLFinite s newlocals) (s' := s)
                                    (hffi := rfl) hTFBodyEntry
                                have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                                  have ho := evalOraclePreserved body
                                    (callEntryStateHOLFinite s newlocals)
                                    (some (.returned retv)) postState hbody
                                  simpa [callEntryStateHOLFinite] using ho
                                have hKtree : K (.inr (some (.returned retv),
                                    bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                                  have hbstT : bstHOL ({ postState with locals := s.locals } :
                                      PanSemStateFiniteExact width σ) =
                                      { bstHOL postState with locals := s.locals } :=
                                    bstHOL_setLocals _ _
                                  rw [hres, ht, hbstT]
                                  rw [show K (.inr (some (.returned retv),
                                      bstHOL postState)) =
                                    holMrec hProgStep
                                      (hHandleCallRet (some (none, handlerOpt)) returnShape
                                      (bstHOL s) (.inr (some (.returned retv),
                                        bstHOL postState))) from rfl]
                                  rw [holMrecHandleCallRetLemma]
                                  simp only [hs, Bool.true_eq_false, ite_false]
                                  rfl
                                have hKTF : TreeForward postState
                                    (K (.inr (some (.returned retv),
                                      bstHOL postState))) res t :=
                                  TreeForward_of_ret hKtree (by simp [ht])
                                have hBind := TreeForward_bind hTFBody hOraBody hKTF
                                rw [hTreeEq]
                                exact TreeForward_tau hBind
                            | some binding =>
                                try dsimp only at hEval
                                rcases binding with ⟨kind, name⟩
                                rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq,
                                  isValidValueBst s kind name retv] at hEval
                                cases hvalid : isValidValueBState (bstHOL s) kind name retv with
                                | true =>
                                    try dsimp only at hEval
                                    simp only [hvalid, ite_true] at hEval
                                    have hres : res = none :=
                                      (Prod.mk.inj hEval).1.symm
                                    have ht : t = setKvarHOLFinite kind name retv
                                        { postState with locals := s.locals } :=
                                      (Prod.mk.inj hEval).2.symm
                                    have hNTBody :
                                        (some (.returned retv) :
                                          Option (PanSemResultExact width)) ≠
                                          some .timeOut := by
                                      intro h
                                      cases h
                                    have hTFBodyEntry : TreeForward
                                        (callEntryStateHOLFinite s newlocals)
                                        (evalTree body
                                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                                        (some (.returned retv)) postState :=
                                      hP (some (.returned retv)) postState hbody hNTBody
                                    have hTFBody : TreeForward s
                                        (evalTree body
                                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                                        (some (.returned retv)) postState :=
                                      TreeForward_of_ffi_eq
                                        (s := callEntryStateHOLFinite s newlocals) (s' := s)
                                        (hffi := rfl) hTFBodyEntry
                                    have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                                      have ho := evalOraclePreserved body
                                        (callEntryStateHOLFinite s newlocals)
                                        (some (.returned retv)) postState hbody
                                      simpa [callEntryStateHOLFinite] using ho
                                    have hKtree : K (.inr (some (.returned retv),
                                        bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                                      have hbstT : bstHOL ({ postState with locals := s.locals } :
                                          PanSemStateFiniteExact width σ) =
                                          { bstHOL postState with locals := s.locals } :=
                                        bstHOL_setLocals _ _
                                      have hbstK : bstHOL (setKvarHOLFinite kind name retv
                                          { postState with locals := s.locals } :
                                          PanSemStateFiniteExact width σ) =
                                          setKvarBState kind name retv
                                            { bstHOL postState with locals := s.locals } := by
                                        rw [bstHOL_setKvar', hbstT]
                                      rw [hres, ht, hbstK]
                                      rw [show K (.inr (some (.returned retv),
                                          bstHOL postState)) =
                                        holMrec hProgStep
                                          (hHandleCallRet
                                            (some (some (kind, name), handlerOpt)) returnShape
                                          (bstHOL s) (.inr (some (.returned retv),
                                            bstHOL postState))) from rfl]
                                      rw [holMrecHandleCallRetLemma]
                                      simp only [hs, ite_true, Bool.true_eq_false, ite_false,
                                        hvalid, ite_true]
                                      rfl
                                    have hKTF : TreeForward postState
                                        (K (.inr (some (.returned retv),
                                          bstHOL postState))) res t :=
                                      TreeForward_of_ret hKtree (by simp [ht])
                                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                                    rw [hTreeEq]
                                    exact TreeForward_tau hBind
                                | false =>
                                    try dsimp only at hEval
                                    simp only [hvalid, Bool.false_eq_true, ite_false] at hEval
                                    have hres : res = some .error :=
                                      (Prod.mk.inj hEval).1.symm
                                    have ht : t = postState :=
                                      (Prod.mk.inj hEval).2.symm
                                    have hNTBody :
                                        (some (.returned retv) :
                                          Option (PanSemResultExact width)) ≠
                                          some .timeOut := by
                                      intro h
                                      cases h
                                    have hTFBodyEntry : TreeForward
                                        (callEntryStateHOLFinite s newlocals)
                                        (evalTree body
                                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                                        (some (.returned retv)) postState :=
                                      hP (some (.returned retv)) postState hbody hNTBody
                                    have hTFBody : TreeForward s
                                        (evalTree body
                                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                                        (some (.returned retv)) postState :=
                                      TreeForward_of_ffi_eq
                                        (s := callEntryStateHOLFinite s newlocals) (s' := s)
                                        (hffi := rfl) hTFBodyEntry
                                    have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                                      have ho := evalOraclePreserved body
                                        (callEntryStateHOLFinite s newlocals)
                                        (some (.returned retv)) postState hbody
                                      simpa [callEntryStateHOLFinite] using ho
                                    have hKtree : K (.inr (some (.returned retv),
                                        bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                                      rw [hres, ht]
                                      rw [show K (.inr (some (.returned retv),
                                          bstHOL postState)) =
                                        holMrec hProgStep
                                          (hHandleCallRet
                                            (some (some (kind, name), handlerOpt)) returnShape
                                          (bstHOL s) (.inr (some (.returned retv),
                                            bstHOL postState))) from rfl]
                                      rw [holMrecHandleCallRetLemma]
                                      simp only [hs, Bool.true_eq_false, ite_false,
                                        hvalid, Bool.false_eq_true, ite_false]
                                    have hKTF : TreeForward postState
                                        (K (.inr (some (.returned retv),
                                          bstHOL postState))) res t :=
                                      TreeForward_of_ret hKtree (by simp [ht])
                                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                                    rw [hTreeEq]
                                    exact TreeForward_tau hBind
                | exception eid exn =>
                    try dsimp only at hEval
                    cases callType with
                    | none =>
                        try dsimp only at hEval
                        have hres : res = some (.exception eid exn) :=
                          (Prod.mk.inj hEval).1.symm
                        have ht : t = emptyLocalsHOLFinite postState :=
                          (Prod.mk.inj hEval).2.symm
                        have hNTBody :
                            (some (.exception eid exn) :
                              Option (PanSemResultExact width)) ≠ some .timeOut := by
                          intro h
                          cases h
                        have hTFBodyEntry : TreeForward
                            (callEntryStateHOLFinite s newlocals)
                            (evalTree body
                              (bstHOL (callEntryStateHOLFinite s newlocals)))
                            (some (.exception eid exn)) postState :=
                          hP (some (.exception eid exn)) postState hbody hNTBody
                        have hTFBody : TreeForward s
                            (evalTree body
                              (bstHOL (callEntryStateHOLFinite s newlocals)))
                            (some (.exception eid exn)) postState :=
                          TreeForward_of_ffi_eq (s := callEntryStateHOLFinite s newlocals)
                            (s' := s) (hffi := rfl) hTFBodyEntry
                        have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                          have ho := evalOraclePreserved body
                            (callEntryStateHOLFinite s newlocals)
                            (some (.exception eid exn)) postState hbody
                          simpa [callEntryStateHOLFinite] using ho
                        have hKtree : K (.inr (some (.exception eid exn),
                            bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                          rw [hres, ht, bstHOL_emptyLocals]
                          rw [show K (.inr (some (.exception eid exn), bstHOL postState)) =
                            holMrec hProgStep
                              (hHandleCallRet
                                (none : Option (Option (VarKind × MlS) ×
                                  Option (MlS × MlS × ProgHOL width))) returnShape
                              (bstHOL s) (.inr (some (.exception eid exn),
                                bstHOL postState))) from rfl]
                          rw [holMrecHandleCallRetLemma]
                        have hKTF : TreeForward postState
                            (K (.inr (some (.exception eid exn), bstHOL postState))) res t :=
                          TreeForward_of_ret hKtree (by simp [ht])
                        have hBind := TreeForward_bind hTFBody hOraBody hKTF
                        rw [hTreeEq]
                        exact TreeForward_tau hBind
                    | some inner =>
                        try dsimp only at hEval
                        rcases inner with ⟨kindOpt, handlerOpt⟩
                        cases handlerOpt with
                        | none =>
                            try dsimp only at hEval
                            have hres : res = some (.exception eid exn) :=
                              (Prod.mk.inj hEval).1.symm
                            have ht : t = emptyLocalsHOLFinite postState :=
                              (Prod.mk.inj hEval).2.symm
                            have hNTBody :
                                (some (.exception eid exn) :
                                  Option (PanSemResultExact width)) ≠ some .timeOut := by
                              intro h
                              cases h
                            have hTFBodyEntry : TreeForward
                                (callEntryStateHOLFinite s newlocals)
                                (evalTree body
                                  (bstHOL (callEntryStateHOLFinite s newlocals)))
                                (some (.exception eid exn)) postState :=
                              hP (some (.exception eid exn)) postState hbody hNTBody
                            have hTFBody : TreeForward s
                                (evalTree body
                                  (bstHOL (callEntryStateHOLFinite s newlocals)))
                                (some (.exception eid exn)) postState :=
                              TreeForward_of_ffi_eq
                                (s := callEntryStateHOLFinite s newlocals) (s' := s)
                                (hffi := rfl) hTFBodyEntry
                            have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                              have ho := evalOraclePreserved body
                                (callEntryStateHOLFinite s newlocals)
                                (some (.exception eid exn)) postState hbody
                              simpa [callEntryStateHOLFinite] using ho
                            have hKtree : K (.inr (some (.exception eid exn),
                                bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                              rw [hres, ht, bstHOL_emptyLocals]
                              rw [show K (.inr (some (.exception eid exn),
                                  bstHOL postState)) =
                                holMrec hProgStep (hHandleCallRet (some (kindOpt, none)) returnShape
                                  (bstHOL s) (.inr (some (.exception eid exn),
                                    bstHOL postState))) from rfl]
                              rw [holMrecHandleCallRetLemma]
                            have hKTF : TreeForward postState
                                (K (.inr (some (.exception eid exn),
                                  bstHOL postState))) res t :=
                              TreeForward_of_ret hKtree (by simp [ht])
                            have hBind := TreeForward_bind hTFBody hOraBody hKTF
                            rw [hTreeEq]
                            exact TreeForward_tau hBind
                        | some handlerInfo =>
                            try dsimp only at hEval
                            rcases handlerInfo with ⟨handlerId, handlerVar, handlerProgram⟩
                            by_cases he : eid = handlerId
                            · rw [ite_eq_left he] at hEval
                              cases hsl : s.eshapes.lookup eid with
                              | none =>
                                  try dsimp only at hEval
                                  simp only [hsl] at hEval
                                  have hres : res = some .error :=
                                    (Prod.mk.inj hEval).1.symm
                                  have ht : t = postState :=
                                    (Prod.mk.inj hEval).2.symm
                                  have hNTBody :
                                      (some (.exception eid exn) :
                                        Option (PanSemResultExact width)) ≠
                                        some .timeOut := by
                                    intro h
                                    cases h
                                  have hTFBodyEntry : TreeForward
                                      (callEntryStateHOLFinite s newlocals)
                                      (evalTree body
                                        (bstHOL (callEntryStateHOLFinite s newlocals)))
                                      (some (.exception eid exn)) postState :=
                                    hP (some (.exception eid exn)) postState hbody hNTBody
                                  have hTFBody : TreeForward s
                                      (evalTree body
                                        (bstHOL (callEntryStateHOLFinite s newlocals)))
                                      (some (.exception eid exn)) postState :=
                                    TreeForward_of_ffi_eq
                                      (s := callEntryStateHOLFinite s newlocals) (s' := s)
                                      (hffi := rfl) hTFBodyEntry
                                  have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                                    have ho := evalOraclePreserved body
                                      (callEntryStateHOLFinite s newlocals)
                                      (some (.exception eid exn)) postState hbody
                                    simpa [callEntryStateHOLFinite] using ho
                                  have hKtree : K (.inr (some (.exception eid exn),
                                      bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                                    rw [hres, ht]
                                    rw [show K (.inr (some (.exception eid exn),
                                        bstHOL postState)) =
                                      holMrec hProgStep
                                        (hHandleCallRet
                                          (some (kindOpt,
                                            some (handlerId, handlerVar, handlerProgram)))
                                          returnShape
                                        (bstHOL s) (.inr (some (.exception eid exn),
                                          bstHOL postState))) from rfl]
                                    rw [holMrecHandleCallRetLemma]
                                    have hslB : (bstHOL s).eshapes.lookup handlerId = none := by
                                      rw [show (bstHOL s).eshapes = s.eshapes from rfl, ← he]
                                      exact hsl
                                    simp only [he, ite_true, hslB]
                                  have hKTF : TreeForward postState
                                      (K (.inr (some (.exception eid exn),
                                        bstHOL postState))) res t :=
                                    TreeForward_of_ret hKtree (by simp [ht])
                                  have hBind := TreeForward_bind hTFBody hOraBody hKTF
                                  rw [hTreeEq]
                                  exact TreeForward_tau hBind
                              | some sh =>
                                  try dsimp only at hEval
                                  have hslB : (bstHOL s).eshapes.lookup handlerId = some sh := by
                                    rw [show (bstHOL s).eshapes = s.eshapes from rfl, ← he]
                                    exact hsl
                                  rw [hsl] at hEval
                                  dsimp only at hEval
                                  rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq,
                                    isValidValueBst s .local handlerVar exn] at hEval
                                  by_cases hcond :
                                      shapeEqHOL (shapeOfHOLExact exn) sh = true ∧
                                        isValidValueBState (bstHOL s) .local handlerVar
                                          exn = true
                                  · have hshapeVal : shapeOfHOLExact exn = sh :=
                                      (shapeEqHOL_eq_true _ _).mp hcond.1
                                    have hvalidS :
                                        isValidValueHOLExact
                                          s.toExact .local handlerVar exn = true := by
                                      rw [← PanSemStateFiniteExact.isValidValueHOLFinite_eq,
                                        isValidValueBst s .local handlerVar exn]
                                      exact hcond.2
                                    have hcondEval : (shapeEqHOL (shapeOfHOLExact exn) sh &&
                                        isValidValueBState (bstHOL s) .local handlerVar
                                          exn) = true := by
                                      rw [Bool.and_eq_true]
                                      exact ⟨hcond.1, hcond.2⟩
                                    simp only [hcondEval, ite_true] at hEval
                                    let handlerState : PanSemStateFiniteExact width σ :=
                                      setVarHOLFinite handlerVar exn
                                        { postState with locals := s.locals }
                                    have hHandlerSpec := ihException values
                                      (body, newlocals, returnShape) body
                                      (newlocals, returnShape) newlocals returnShape
                                      (some (.exception eid exn), postState)
                                      (some (.exception eid exn)) postState
                                      (.exception eid exn) eid exn
                                      (kindOpt,
                                        some (handlerId, handlerVar, handlerProgram))
                                      kindOpt
                                      (some (handlerId, handlerVar, handlerProgram))
                                      (handlerId, (handlerVar, handlerProgram))
                                      handlerId (handlerVar, handlerProgram)
                                      handlerVar handlerProgram sh
                                      ⟨hargsS, hlook, rfl, rfl, hk, hbody.symm,
                                        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                        he, hsl, hshapeVal, hvalidS⟩
                                    have hhandler : evaluateHOLFiniteState handlerState
                                        handlerProgram = (res, t) := by
                                      simpa only [handlerState] using hEval
                                    have hTFHandlerEntry : TreeForward handlerState
                                        (evalTree handlerProgram (bstHOL handlerState))
                                        res t := hHandlerSpec res t hhandler hnt
                                    have hTFHandler : TreeForward postState
                                        (evalTree handlerProgram (bstHOL handlerState))
                                        res t :=
                                      TreeForward_of_ffi_eq (s := handlerState)
                                        (s' := postState) (hffi := rfl) hTFHandlerEntry
                                    have hOraHandler : t.ffi.oracle =
                                        postState.ffi.oracle := by
                                      have ho := evalOraclePreserved handlerProgram
                                        handlerState res t hhandler
                                      simpa [handlerState, setVarHOLFinite] using ho
                                    let KH : PanItreePayload width → HolPtree width :=
                                      fun a => holMrec hProgStep
                                        (ret (.inr (match a with
                                          | .inl _ => (some .error, bstHOL postState)
                                          | .inr answer' => answer')))
                                    have hKHTree : KH (.inr (res, bstHOL t)) =
                                        ret (.inr (res, bstHOL t)) := by
                                      dsimp only [KH]
                                      rw [holMrec_simps_ret]
                                    have hTreeHandler : TreeForward postState
                                        (tau (holBind
                                          (evalTree handlerProgram
                                            (bstHOL handlerState)) KH)) res t := by
                                      have hKHTF : TreeForward t
                                          (KH (.inr (res, bstHOL t))) res t :=
                                        TreeForward_of_ret hKHTree rfl
                                      exact TreeForward_tau
                                        (TreeForward_bind hTFHandler hOraHandler hKHTF)
                                    have hKtree : K (.inr (some (.exception eid exn),
                                        bstHOL postState)) =
                                        tau (holBind
                                          (evalTree handlerProgram
                                            (bstHOL handlerState)) KH) := by
                                      rw [show K (.inr (some (.exception eid exn),
                                          bstHOL postState)) =
                                        holMrec hProgStep
                                          (hHandleCallRet
                                            (some (kindOpt,
                                              some (handlerId, handlerVar, handlerProgram)))
                                            returnShape (bstHOL s)
                                            (.inr (some (.exception eid exn),
                                              bstHOL postState))) from rfl]
                                      rw [holMrecHandleCallRetLemma]
                                      simp only [he, ite_true, hslB]
                                      simp only [hcond.1, hcond.2, and_true, ite_true]
                                      change tau (holBind
                                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            handlerProgram
                                            (setVarBState handlerVar exn
                                              { bstHOL postState with
                                                locals := (bstHOL s).locals }))
                                          KH) =
                                        tau (holBind
                                          (evalTree handlerProgram
                                            (bstHOL handlerState)) KH)
                                      simp only [evalTree, handlerState,
                                        bstHOL_setVar, bstHOL_setLocals]
                                      all_goals rfl
                                    have hNTBody :
                                        (some (.exception eid exn) :
                                          Option (PanSemResultExact width)) ≠
                                          some .timeOut := by
                                      intro h
                                      cases h
                                    have hTFBodyEntry : TreeForward
                                        (callEntryStateHOLFinite s newlocals)
                                        (evalTree body
                                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                                        (some (.exception eid exn)) postState :=
                                      hP (some (.exception eid exn)) postState hbody hNTBody
                                    have hTFBody : TreeForward s
                                        (evalTree body
                                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                                        (some (.exception eid exn)) postState :=
                                      TreeForward_of_ffi_eq
                                        (s := callEntryStateHOLFinite s newlocals) (s' := s)
                                        (hffi := rfl) hTFBodyEntry
                                    have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                                      have ho := evalOraclePreserved body
                                        (callEntryStateHOLFinite s newlocals)
                                        (some (.exception eid exn)) postState hbody
                                      simpa [callEntryStateHOLFinite] using ho
                                    have hKTF : TreeForward postState
                                        (K (.inr (some (.exception eid exn),
                                          bstHOL postState))) res t := by
                                      rw [hKtree]
                                      exact hTreeHandler
                                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                                    rw [hTreeEq]
                                    exact TreeForward_tau hBind
                                  · have hboolFalse : ¬ ((shapeEqHOL (shapeOfHOLExact exn) sh &&
                                        isValidValueBState (bstHOL s) .local handlerVar
                                          exn) = true) := by
                                      intro h
                                      rcases (Bool.and_eq_true _ _).mp h with ⟨h1, h2⟩
                                      exact hcond ⟨h1, h2⟩
                                    simp only [hboolFalse] at hEval
                                    have hres : res = some .error :=
                                      (Prod.mk.inj hEval).1.symm
                                    have ht : t = postState :=
                                      (Prod.mk.inj hEval).2.symm
                                    have hNTBody :
                                        (some (.exception eid exn) :
                                          Option (PanSemResultExact width)) ≠
                                          some .timeOut := by
                                      intro h
                                      cases h
                                    have hTFBodyEntry : TreeForward
                                        (callEntryStateHOLFinite s newlocals)
                                        (evalTree body
                                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                                        (some (.exception eid exn)) postState :=
                                      hP (some (.exception eid exn)) postState hbody hNTBody
                                    have hTFBody : TreeForward s
                                        (evalTree body
                                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                                        (some (.exception eid exn)) postState :=
                                      TreeForward_of_ffi_eq
                                        (s := callEntryStateHOLFinite s newlocals) (s' := s)
                                        (hffi := rfl) hTFBodyEntry
                                    have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                                      have ho := evalOraclePreserved body
                                        (callEntryStateHOLFinite s newlocals)
                                        (some (.exception eid exn)) postState hbody
                                      simpa [callEntryStateHOLFinite] using ho
                                    have hKtree : K (.inr (some (.exception eid exn),
                                        bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                                      rw [hres, ht]
                                      rw [show K (.inr (some (.exception eid exn),
                                          bstHOL postState)) =
                                        holMrec hProgStep
                                          (hHandleCallRet
                                            (some (kindOpt,
                                              some (handlerId, handlerVar, handlerProgram)))
                                            returnShape (bstHOL s)
                                            (.inr (some (.exception eid exn),
                                              bstHOL postState))) from rfl]
                                      rw [holMrecHandleCallRetLemma]
                                      simp only [he, ite_true, hslB]
                                      have hcondFalse :
                                          ¬ (shapeEqHOL (shapeOfHOLExact exn) sh = true ∧
                                          isValidValueBState (bstHOL s) .local handlerVar
                                            exn = true) := by
                                        intro h
                                        exact hcond h
                                      simp only [hcondFalse, ite_false]
                                    have hKTF : TreeForward postState
                                        (K (.inr (some (.exception eid exn),
                                          bstHOL postState))) res t :=
                                      TreeForward_of_ret hKtree (by simp [ht])
                                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                                    rw [hTreeEq]
                                    exact TreeForward_tau hBind
                            · rw [ite_eq_right he] at hEval
                              have hres : res = some (.exception eid exn) :=
                                (Prod.mk.inj hEval).1.symm
                              have ht : t = emptyLocalsHOLFinite postState :=
                                (Prod.mk.inj hEval).2.symm
                              have hNTBody :
                                  (some (.exception eid exn) :
                                    Option (PanSemResultExact width)) ≠ some .timeOut := by
                                intro h
                                cases h
                              have hTFBodyEntry : TreeForward
                                  (callEntryStateHOLFinite s newlocals)
                                  (evalTree body
                                    (bstHOL (callEntryStateHOLFinite s newlocals)))
                                  (some (.exception eid exn)) postState :=
                                hP (some (.exception eid exn)) postState hbody hNTBody
                              have hTFBody : TreeForward s
                                  (evalTree body
                                    (bstHOL (callEntryStateHOLFinite s newlocals)))
                                  (some (.exception eid exn)) postState :=
                                TreeForward_of_ffi_eq
                                  (s := callEntryStateHOLFinite s newlocals) (s' := s)
                                  (hffi := rfl) hTFBodyEntry
                              have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                                have ho := evalOraclePreserved body
                                  (callEntryStateHOLFinite s newlocals)
                                  (some (.exception eid exn)) postState hbody
                                simpa [callEntryStateHOLFinite] using ho
                              have hKtree : K (.inr (some (.exception eid exn),
                                  bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                                rw [hres, ht, bstHOL_emptyLocals]
                                rw [show K (.inr (some (.exception eid exn),
                                    bstHOL postState)) =
                                  holMrec hProgStep
                                    (hHandleCallRet
                                      (some (kindOpt,
                                        some (handlerId, handlerVar, handlerProgram)))
                                      returnShape
                                    (bstHOL s) (.inr (some (.exception eid exn),
                                      bstHOL postState))) from rfl]
                                rw [holMrecHandleCallRetLemma]
                                simp only [he, ite_false]
                              have hKTF : TreeForward postState
                                  (K (.inr (some (.exception eid exn),
                                    bstHOL postState))) res t :=
                                TreeForward_of_ret hKtree (by simp [ht])
                              have hBind := TreeForward_bind hTFBody hOraBody hKTF
                              rw [hTreeEq]
                              exact TreeForward_tau hBind
                | finalFfi event =>
                    try dsimp only at hEval
                    have hres : res = some (.finalFfi event) :=
                      (Prod.mk.inj hEval).1.symm
                    have ht : t = emptyLocalsHOLFinite postState :=
                      (Prod.mk.inj hEval).2.symm
                    have hNTBody :
                        (some (.finalFfi event) :
                          Option (PanSemResultExact width)) ≠ some .timeOut := by
                      intro h
                      cases h
                    have hTFBodyEntry : TreeForward
                        (callEntryStateHOLFinite s newlocals)
                        (evalTree body
                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                        (some (.finalFfi event)) postState :=
                      hP (some (.finalFfi event)) postState hbody hNTBody
                    have hTFBody : TreeForward s
                        (evalTree body
                          (bstHOL (callEntryStateHOLFinite s newlocals)))
                        (some (.finalFfi event)) postState :=
                      TreeForward_of_ffi_eq
                        (s := callEntryStateHOLFinite s newlocals) (s' := s)
                        (hffi := rfl) hTFBodyEntry
                    have hOraBody : postState.ffi.oracle = s.ffi.oracle := by
                      have ho := evalOraclePreserved body
                        (callEntryStateHOLFinite s newlocals)
                        (some (.finalFfi event)) postState hbody
                      simpa [callEntryStateHOLFinite] using ho
                    have hKtree : K (.inr (some (.finalFfi event), bstHOL postState)) =
                        ret (.inr (res, bstHOL t)) := by
                      rw [hres, ht, bstHOL_emptyLocals]
                      rw [show K (.inr (some (.finalFfi event), bstHOL postState)) =
                        holMrec hProgStep (hHandleCallRet callType returnShape (bstHOL s)
                          (.inr (some (.finalFfi event), bstHOL postState))) from rfl]
                      rw [holMrecHandleCallRetLemma]
                    have hKTF : TreeForward postState
                        (K (.inr (some (.finalFfi event), bstHOL postState))) res t :=
                      TreeForward_of_ret hKtree (by simp [ht])
                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                    rw [hTreeEq]
                    exact TreeForward_tau hBind

private theorem evalForward_decCall {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (rt : MlS) (shape : ShapeHOL) (functionName : MlS)
    (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
    (s : PanSemStateFiniteExact width σ)
    (ihReturned : ∀ (args : List (ValueHOL width))
        (v2 : ProgHOL width × HolFiniteMapExact MlS (ValueHOL width) × ShapeHOL)
        (prog : ProgHOL width) (v7 : HolFiniteMapExact MlS (ValueHOL width) × ShapeHOL)
        (newlocals : HolFiniteMapExact MlS (ValueHOL width)) (return_sh : ShapeHOL)
        (eval_prog : Option (PanSemResultExact width) × PanSemStateFiniteExact width σ)
        (v : Option (PanSemResultExact width)) (st : PanSemStateFiniteExact width σ)
        (v3 : PanSemResultExact width) (retv : ValueHOL width),
      s.evalListHOLFinite
          (h := fun address => Classical.propDecidable (s.memaddrs address))
          arguments = some args ∧
        PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup functionName args =
          some v2 ∧
        v2 = (prog, v7) ∧ v7 = (newlocals, return_sh) ∧ s.clock ≠ 0 ∧
        eval_prog = evaluateHOLFiniteState
          { s.decClockHOLFinite with locals := newlocals } prog ∧
        eval_prog = (v, st) ∧ v = some v3 ∧ v3 = .returned retv ∧
        shapeOfHOLExact retv = shape ∧ shapeOfHOLExact retv = return_sh →
      EvalForwardSpec (width := width) (σ := σ) continuation
        (PanSemStateFiniteExact.setVarHOLFinite rt retv { st with locals := s.locals }))
    (ihBody : ∀ (args : List (ValueHOL width))
        (v2 : ProgHOL width × HolFiniteMapExact MlS (ValueHOL width) × ShapeHOL)
        (prog : ProgHOL width) (v7 : HolFiniteMapExact MlS (ValueHOL width) × ShapeHOL)
        (newlocals : HolFiniteMapExact MlS (ValueHOL width)) (return_sh : ShapeHOL),
      s.evalListHOLFinite
          (h := fun address => Classical.propDecidable (s.memaddrs address))
          arguments = some args ∧
        PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup functionName args =
          some v2 ∧
        v2 = (prog, v7) ∧ v7 = (newlocals, return_sh) ∧ s.clock ≠ 0 →
      EvalForwardSpec (width := width) (σ := σ) prog
        ({ s.decClockHOLFinite with locals := newlocals } :
          PanSemStateFiniteExact width σ)) :
    EvalForwardSpec (width := width) (σ := σ)
      (.decCall rt shape functionName arguments continuation : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  have hcodeB : (bstHOL s).code = s.code := rfl
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_decCall_fixClockRewrite] at hEval
  simp only [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact] at hEval
  rw [evalList_bstate_classical] at hEval
  cases hargs : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e) with
  | none =>
      simp only [hargs] at hEval
      try dsimp only at hEval
      have hres : res = some .error := (Prod.mk.inj hEval).1.symm
      have ht : t = s := (Prod.mk.inj hEval).2.symm
      rw [hres, ht]
      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
      rw [evalTree,
        @holMrecDecCall width ‹NeZero width› rt shape functionName arguments continuation
          (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
      simp only [hargs]
  | some values =>
      simp only [hargs] at hEval
      cases hlook : PanSemStateFiniteExact.lookupCodeHOLFinite s.code.lookup
          functionName values with
      | none =>
          simp only [hlook] at hEval
          try dsimp only at hEval
          have hres : res = some .error := (Prod.mk.inj hEval).1.symm
          have ht : t = s := (Prod.mk.inj hEval).2.symm
          rw [hres, ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecDecCall width ‹NeZero width› rt shape functionName arguments continuation
              (bstHOL s) (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hargs, lookupCodeCanonicalHOL, hcodeB, hlook]
      | some entry =>
          obtain ⟨body, newlocals, returnShape⟩ := entry
          simp only [hlook] at hEval
          by_cases hk : s.clock = 0
          · rw [ite_eq_left hk] at hEval
            have hres : res = some .timeOut := (Prod.mk.inj hEval).1.symm
            exact absurd hres hnt
          · rw [ite_eq_right hk] at hEval
            obtain ⟨resBody, postState, hbody⟩ :
                ∃ (resBody : Option (PanSemResultExact width))
                  (postState : PanSemStateFiniteExact width σ),
                  evaluateHOLFiniteState (callEntryStateHOLFinite s newlocals) body =
                    (resBody, postState) := ⟨_, _, Prod.mk.eta.symm⟩
            rw [hbody] at hEval
            have hargsS : s.evalListHOLFinite
                (h := fun address => Classical.propDecidable (s.memaddrs address))
                arguments = some values := by
              rw [evalListToBstate s arguments]
              exact hargs
            have hP : EvalForwardSpec (width := width) (σ := σ) body
                (callEntryStateHOLFinite s newlocals) := by
              have h0 := ihBody values (body, newlocals, returnShape) body
                (newlocals, returnShape) newlocals returnShape
                ⟨hargsS, hlook, rfl, rfl, hk⟩
              simpa only [callEntryStateHOLFinite, decClockHOLFinite] using h0
            have hTFBodyFor : ∀ (rb : Option (PanSemResultExact width)),
                rb ≠ some .timeOut →
                evaluateHOLFiniteState (callEntryStateHOLFinite s newlocals) body =
                  (rb, postState) →
                TreeForward s
                  (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                  rb postState := by
              intro rb hntb hb
              have hTFEntry : TreeForward (callEntryStateHOLFinite s newlocals)
                  (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals)))
                  rb postState := hP rb postState hb hntb
              exact TreeForward_of_ffi_eq (s := callEntryStateHOLFinite s newlocals)
                (s' := s) (hffi := rfl) hTFEntry
            have hOraFor : ∀ (rb : Option (PanSemResultExact width)),
                evaluateHOLFiniteState (callEntryStateHOLFinite s newlocals) body =
                  (rb, postState) →
                postState.ffi.oracle = s.ffi.oracle := by
              intro rb hb
              have ho := evalOraclePreserved body
                (callEntryStateHOLFinite s newlocals) rb postState hb
              simpa [callEntryStateHOLFinite] using ho
            let K : PanItreePayload width → HolPtree width := fun a =>
              holMrec hProgStep
                (hHandleDecCallRet rt shape continuation returnShape (bstHOL s) a)
            have hTreeEq : evalTree (.decCall rt shape functionName arguments
                continuation) (bstHOL s) =
                tau (holBind
                  (evalTree body (bstHOL (callEntryStateHOLFinite s newlocals))) K) := by
              rw [evalTree,
                @holMrecDecCall width ‹NeZero width› rt shape functionName arguments
                  continuation (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
              simp only [hargs, lookupCodeCanonicalHOL, hcodeB, hlook]
              rfl
            cases resBody with
            | none =>
                try dsimp only at hEval
                have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                have ht : t = postState := (Prod.mk.inj hEval).2.symm
                have hNTBody : (none : Option (PanSemResultExact width)) ≠
                    some .timeOut := by
                  intro h
                  cases h
                have hTFBody := hTFBodyFor none hNTBody hbody
                have hOraBody := hOraFor none hbody
                have hKtree : K (.inr (none, bstHOL postState)) =
                    ret (.inr (res, bstHOL t)) := by
                  rw [hres, ht]
                  rw [show K (.inr (none, bstHOL postState)) =
                    holMrec hProgStep (hHandleDecCallRet rt shape continuation returnShape
                      (bstHOL s) (.inr (none, bstHOL postState))) from rfl]
                  rw [holMrecHandleDecCallRetLemma]
                have hKTF : TreeForward postState (K (.inr (none, bstHOL postState))) res t :=
                  TreeForward_of_ret hKtree (by simp [ht])
                have hBind := TreeForward_bind hTFBody hOraBody hKTF
                rw [hTreeEq]
                exact TreeForward_tau hBind
            | some r =>
                cases r with
                | error =>
                    try dsimp only at hEval
                    have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                    have ht : t = emptyLocalsHOLFinite postState :=
                      (Prod.mk.inj hEval).2.symm
                    have hNTBody : (some .error : Option (PanSemResultExact width)) ≠
                        some .timeOut := by
                      intro h
                      cases h
                    have hTFBody := hTFBodyFor (some .error) hNTBody hbody
                    have hOraBody := hOraFor (some .error) hbody
                    have hKtree : K (.inr (some .error, bstHOL postState)) =
                        ret (.inr (res, bstHOL t)) := by
                      rw [hres, ht, bstHOL_emptyLocals]
                      rw [show K (.inr (some .error, bstHOL postState)) =
                        holMrec hProgStep (hHandleDecCallRet rt shape continuation returnShape
                          (bstHOL s) (.inr (some .error, bstHOL postState))) from rfl]
                      rw [holMrecHandleDecCallRetLemma]
                    have hKTF : TreeForward postState
                        (K (.inr (some .error, bstHOL postState))) res t :=
                      TreeForward_of_ret hKtree (by simp [ht])
                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                    rw [hTreeEq]
                    exact TreeForward_tau hBind
                | timeOut =>
                    try dsimp only at hEval
                    have hres : res = some .timeOut := (Prod.mk.inj hEval).1.symm
                    exact absurd hres hnt
                | «break» =>
                    try dsimp only at hEval
                    have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                    have ht : t = postState := (Prod.mk.inj hEval).2.symm
                    have hNTBody : (some .break : Option (PanSemResultExact width)) ≠
                        some .timeOut := by
                      intro h
                      cases h
                    have hTFBody := hTFBodyFor (some .break) hNTBody hbody
                    have hOraBody := hOraFor (some .break) hbody
                    have hKtree : K (.inr (some .break, bstHOL postState)) =
                        ret (.inr (res, bstHOL t)) := by
                      rw [hres, ht]
                      rw [show K (.inr (some .break, bstHOL postState)) =
                        holMrec hProgStep (hHandleDecCallRet rt shape continuation returnShape
                          (bstHOL s) (.inr (some .break, bstHOL postState))) from rfl]
                      rw [holMrecHandleDecCallRetLemma]
                    have hKTF : TreeForward postState
                        (K (.inr (some .break, bstHOL postState))) res t :=
                      TreeForward_of_ret hKtree (by simp [ht])
                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                    rw [hTreeEq]
                    exact TreeForward_tau hBind
                | «continue» =>
                    try dsimp only at hEval
                    have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                    have ht : t = postState := (Prod.mk.inj hEval).2.symm
                    have hNTBody : (some .continue : Option (PanSemResultExact width)) ≠
                        some .timeOut := by
                      intro h
                      cases h
                    have hTFBody := hTFBodyFor (some .continue) hNTBody hbody
                    have hOraBody := hOraFor (some .continue) hbody
                    have hKtree : K (.inr (some .continue, bstHOL postState)) =
                        ret (.inr (res, bstHOL t)) := by
                      rw [hres, ht]
                      rw [show K (.inr (some .continue, bstHOL postState)) =
                        holMrec hProgStep (hHandleDecCallRet rt shape continuation returnShape
                          (bstHOL s) (.inr (some .continue, bstHOL postState))) from rfl]
                      rw [holMrecHandleDecCallRetLemma]
                    have hKTF : TreeForward postState
                        (K (.inr (some .continue, bstHOL postState))) res t :=
                      TreeForward_of_ret hKtree (by simp [ht])
                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                    rw [hTreeEq]
                    exact TreeForward_tau hBind
                | returned retv =>
                    try dsimp only at hEval
                    cases hs1 : shapeEqHOL (shapeOfHOLExact retv) shape with
                    | false =>
                        simp only [hs1, Bool.false_and, Bool.false_eq_true,
                          ite_false] at hEval
                        have hres : res = some .error := (Prod.mk.inj hEval).1.symm
                        have ht : t = postState := (Prod.mk.inj hEval).2.symm
                        have hNTBody :
                            (some (.returned retv) : Option (PanSemResultExact width)) ≠
                              some .timeOut := by
                          intro h
                          cases h
                        have hTFBody := hTFBodyFor (some (.returned retv)) hNTBody hbody
                        have hOraBody := hOraFor (some (.returned retv)) hbody
                        have hKtree : K (.inr (some (.returned retv), bstHOL postState)) =
                            ret (.inr (res, bstHOL t)) := by
                          rw [hres, ht]
                          rw [show K (.inr (some (.returned retv), bstHOL postState)) =
                            holMrec hProgStep (hHandleDecCallRet rt shape continuation
                              returnShape (bstHOL s) (.inr (some (.returned retv),
                                bstHOL postState))) from rfl]
                          rw [holMrecHandleDecCallRetLemma]
                          simp only [hs1, Bool.false_eq_true, false_and, ite_false]
                        have hKTF : TreeForward postState
                            (K (.inr (some (.returned retv), bstHOL postState))) res t :=
                          TreeForward_of_ret hKtree (by simp [ht])
                        have hBind := TreeForward_bind hTFBody hOraBody hKTF
                        rw [hTreeEq]
                        exact TreeForward_tau hBind
                    | true =>
                        cases hs2 : shapeEqHOL (shapeOfHOLExact retv) returnShape with
                        | false =>
                            simp only [hs1, hs2, Bool.true_and,
                              Bool.false_eq_true, ite_false] at hEval
                            have hres : res = some .error :=
                              (Prod.mk.inj hEval).1.symm
                            have ht : t = postState :=
                              (Prod.mk.inj hEval).2.symm
                            have hNTBody :
                                (some (.returned retv) :
                                  Option (PanSemResultExact width)) ≠ some .timeOut := by
                              intro h
                              cases h
                            have hTFBody := hTFBodyFor (some (.returned retv)) hNTBody hbody
                            have hOraBody := hOraFor (some (.returned retv)) hbody
                            have hKtree : K (.inr (some (.returned retv),
                                bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                              rw [hres, ht]
                              rw [show K (.inr (some (.returned retv),
                                  bstHOL postState)) =
                                holMrec hProgStep (hHandleDecCallRet rt shape continuation
                                  returnShape (bstHOL s) (.inr (some (.returned retv),
                                    bstHOL postState))) from rfl]
                              rw [holMrecHandleDecCallRetLemma]
                              simp only [hs1, hs2, true_and, Bool.false_eq_true,
                                ite_false]
                            have hKTF : TreeForward postState
                                (K (.inr (some (.returned retv),
                                  bstHOL postState))) res t :=
                              TreeForward_of_ret hKtree (by simp [ht])
                            have hBind := TreeForward_bind hTFBody hOraBody hKTF
                            rw [hTreeEq]
                            exact TreeForward_tau hBind
                        | true =>
                            simp only [hs1, hs2, Bool.true_and, ite_true] at hEval
                            let contState : PanSemStateFiniteExact width σ :=
                              setVarHOLFinite rt retv
                                { postState with locals := s.locals }
                            obtain ⟨resCont, tCont, hcontOut⟩ :
                                ∃ (resCont : Option (PanSemResultExact width))
                                  (tCont : PanSemStateFiniteExact width σ),
                                  evaluateHOLFiniteState contState continuation =
                                    (resCont, tCont) := ⟨_, _, Prod.mk.eta.symm⟩
                            rw [hcontOut] at hEval
                            try simp only at hEval
                            have hres : res = resCont :=
                              (Prod.mk.inj hEval).1.symm
                            have ht : t = { tCont with
                                locals := HolFiniteMapExact.resVarEq tCont.locals
                                  (rt, s.locals.lookup rt) } :=
                              (Prod.mk.inj hEval).2.symm
                            have hNTBody :
                                (some (.returned retv) :
                                  Option (PanSemResultExact width)) ≠ some .timeOut := by
                              intro h
                              cases h
                            have hTFBody := hTFBodyFor (some (.returned retv)) hNTBody hbody
                            have hOraBody := hOraFor (some (.returned retv)) hbody
                            have hshapeVal : shapeOfHOLExact retv = shape :=
                              (shapeEqHOL_eq_true _ _).mp hs1
                            have hshapeRet : shapeOfHOLExact retv = returnShape :=
                              (shapeEqHOL_eq_true _ _).mp hs2
                            have hPcont := ihReturned values
                              (body, newlocals, returnShape) body
                              (newlocals, returnShape) newlocals returnShape
                              (some (.returned retv), postState)
                              (some (.returned retv)) postState
                              (.returned retv) retv
                              ⟨hargsS, hlook, rfl, rfl, hk, hbody.symm, rfl, rfl,
                                rfl, hshapeVal, hshapeRet⟩
                            have hntCont : resCont ≠ some .timeOut := by
                              intro h
                              apply hnt
                              rw [hres]
                              exact h
                            have hTFContEntry : TreeForward contState
                                (evalTree continuation (bstHOL contState)) resCont tCont :=
                              hPcont resCont tCont hcontOut hntCont
                            have hTFCont : TreeForward postState
                                (evalTree continuation (bstHOL contState)) resCont tCont :=
                              TreeForward_of_ffi_eq (s := contState) (s' := postState)
                                (hffi := rfl) hTFContEntry
                            have hOraCont : tCont.ffi.oracle = postState.ffi.oracle := by
                              have ho := evalOraclePreserved continuation contState
                                resCont tCont hcontOut
                              simpa [contState, setVarHOLFinite] using ho
                            let Kcont : PanItreePayload width → HolPtree width := fun a =>
                              holMrec hProgStep
                                (ret (.inr (match a with
                                  | .inl _ => (some .error, bstHOL postState)
                                  | .inr (result, state'') =>
                                      (result, { state'' with
                                        locals := resVarHOLFinite state''.locals
                                          (rt, (bstHOL s).locals.lookup rt) }))))
                            have hKcontTree : Kcont (.inr (resCont, bstHOL tCont)) =
                                ret (.inr (res, bstHOL t)) := by
                              dsimp only [Kcont]
                              rw [holMrec_simps_ret]
                              rw [hres, ht, bstHOL_resVar]
                              all_goals rfl
                            have hKcontTF : TreeForward tCont
                                (Kcont (.inr (resCont, bstHOL tCont))) res t :=
                              TreeForward_of_ret hKcontTree (by simp [ht])
                            have hTreeCont : TreeForward postState
                                (tau (holBind (evalTree continuation
                                  (bstHOL contState)) Kcont)) res t := by
                              exact TreeForward_tau
                                (TreeForward_bind hTFCont hOraCont hKcontTF)
                            have hKtree : K (.inr (some (.returned retv),
                                bstHOL postState)) =
                                tau (holBind (evalTree continuation
                                  (bstHOL contState)) Kcont) := by
                              rw [show K (.inr (some (.returned retv),
                                  bstHOL postState)) =
                                holMrec hProgStep (hHandleDecCallRet rt shape continuation
                                  returnShape (bstHOL s) (.inr (some (.returned retv),
                                    bstHOL postState))) from rfl]
                              rw [holMrecHandleDecCallRetLemma]
                              simp only [hs1, hs2, true_and, ite_true]
                              simp only [evalTree, contState, bstHOL_setVar,
                                bstHOL_setLocals, Kcont]
                              all_goals rfl
                            have hKTF : TreeForward postState
                                (K (.inr (some (.returned retv),
                                  bstHOL postState))) res t := by
                              rw [hKtree]
                              exact hTreeCont
                            have hBind := TreeForward_bind hTFBody hOraBody hKTF
                            rw [hTreeEq]
                            exact TreeForward_tau hBind
                | exception eid exn =>
                    try dsimp only at hEval
                    have hres : res = some (.exception eid exn) :=
                      (Prod.mk.inj hEval).1.symm
                    have ht : t = emptyLocalsHOLFinite postState :=
                      (Prod.mk.inj hEval).2.symm
                    have hNTBody :
                        (some (.exception eid exn) :
                          Option (PanSemResultExact width)) ≠ some .timeOut := by
                      intro h
                      cases h
                    have hTFBody := hTFBodyFor (some (.exception eid exn)) hNTBody hbody
                    have hOraBody := hOraFor (some (.exception eid exn)) hbody
                    have hKtree : K (.inr (some (.exception eid exn),
                        bstHOL postState)) = ret (.inr (res, bstHOL t)) := by
                      rw [hres, ht, bstHOL_emptyLocals]
                      rw [show K (.inr (some (.exception eid exn), bstHOL postState)) =
                        holMrec hProgStep (hHandleDecCallRet rt shape continuation
                          returnShape (bstHOL s) (.inr (some (.exception eid exn),
                            bstHOL postState))) from rfl]
                      rw [holMrecHandleDecCallRetLemma]
                    have hKTF : TreeForward postState
                        (K (.inr (some (.exception eid exn), bstHOL postState))) res t :=
                      TreeForward_of_ret hKtree (by simp [ht])
                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                    rw [hTreeEq]
                    exact TreeForward_tau hBind
                | finalFfi event =>
                    try dsimp only at hEval
                    have hres : res = some (.finalFfi event) :=
                      (Prod.mk.inj hEval).1.symm
                    have ht : t = emptyLocalsHOLFinite postState :=
                      (Prod.mk.inj hEval).2.symm
                    have hNTBody :
                        (some (.finalFfi event) :
                          Option (PanSemResultExact width)) ≠ some .timeOut := by
                      intro h
                      cases h
                    have hTFBody := hTFBodyFor (some (.finalFfi event)) hNTBody hbody
                    have hOraBody := hOraFor (some (.finalFfi event)) hbody
                    have hKtree : K (.inr (some (.finalFfi event), bstHOL postState)) =
                        ret (.inr (res, bstHOL t)) := by
                      rw [hres, ht, bstHOL_emptyLocals]
                      rw [show K (.inr (some (.finalFfi event), bstHOL postState)) =
                        holMrec hProgStep (hHandleDecCallRet rt shape continuation
                          returnShape (bstHOL s) (.inr (some (.finalFfi event),
                            bstHOL postState))) from rfl]
                      rw [holMrecHandleDecCallRetLemma]
                    have hKTF : TreeForward postState
                        (K (.inr (some (.finalFfi event), bstHOL postState))) res t :=
                      TreeForward_of_ret hKtree (by simp [ht])
                    have hBind := TreeForward_bind hTFBody hOraBody hKTF
                    rw [hTreeEq]
                    exact TreeForward_tau hBind

/-- Flapjack-specific assembly of the forward specification by the tagged
    `evaluateIndHOL` induction principle.  HOL proves the corresponding facts
    by `recInduct evaluate_ind` and does not name this assembled invariant. -/
theorem evalForwardSpec_all {width : Nat} {σ : Type} [NeZero width] [Nonempty σ] :
    ∀ (p : ProgHOL width) (s : PanSemStateFiniteExact width σ),
      EvalForwardSpec (width := width) (σ := σ) p s := by
  classical
  intro p s
  refine evaluateIndHOL
    (P := fun ps : ProgHOL width × PanSemStateFiniteExact width σ =>
      EvalForwardSpec (width := width) (σ := σ) ps.1 ps.2) ?_ p s
  refine ⟨?skip, ?dec, ?assign, ?primitive, ?store, ?store32, ?storeByte,
    ?shMemLoad, ?shMemStore, ?seq, ?ite, ?brk, ?cont, ?whl, ?ret, ?rai,
    ?tick, ?annot, ?call, ?decCall, ?ext⟩
  case skip =>
    intro s
    exact evalForward_skip s
  case dec =>
    intro v sh e prog s ih
    exact evalForward_dec v sh e prog s ih
  case assign =>
    intro vk v src s
    exact evalForward_assign vk v src s
  case primitive =>
    intro v pop es s
    exact evalForward_primitive v pop es s
  case store =>
    intro dst src s
    exact evalForward_store dst src s
  case store32 =>
    intro dst src s
    exact evalForward_store32 dst src s
  case storeByte =>
    intro dst src s
    exact evalForward_storeByte dst src s
  case shMemLoad =>
    intro op vk v ad s
    exact evalForward_shMemLoad op vk v ad s
  case shMemStore =>
    intro op ad e s
    exact evalForward_shMemStore op ad e s
  case seq =>
    intro c1 c2 s ⟨ih2, ih1⟩
    exact evalForward_seq c1 c2 s ih1 ih2
  case ite =>
    intro e c1 c2 s ih
    exact evalForward_ite e c1 c2 s ih
  case brk =>
    intro s
    exact evalForward_break s
  case cont =>
    intro s
    exact evalForward_continue s
  case whl =>
    intro e c s ⟨ihc, ihn, ihb⟩
    exact evalForward_while e c s ihc ihn ihb
  case ret =>
    intro e s
    exact evalForward_return e s
  case rai =>
    intro eid e s
    exact evalForward_raise eid e s
  case tick =>
    intro s
    exact evalForward_tick s
  case annot =>
    intro v0 v1 s
    exact evalForward_annot v0 v1 s
  case call =>
    intro callType fname argexps s ⟨ihErr, ihBody⟩
    exact evalForward_call callType fname argexps s ihErr ihBody
  case decCall =>
    intro rt shape fname argexps prog1 s ⟨ihRet, ihBody⟩
    exact evalForward_decCall rt shape fname argexps prog1 s ihRet ihBody
  case ext =>
    intro f a b c d s
    exact evalForward_extCall f a b c d s

end Flapjack
