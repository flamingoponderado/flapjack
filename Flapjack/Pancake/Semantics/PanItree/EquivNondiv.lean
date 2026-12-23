module

public import Flapjack.Pancake.Semantics.PanItree.NondivInr

@[expose] public section

/-!
# `pan_itreeEquivProof`: a non-diverging `ltree` result is not a `TimeOut`

HOL `pan_itreeEquivProofScript.sml:381` `nondiv_not_timeout`: if the `ltree`
observation of `mrec h_prog (h_prog (p, s))` reaches `Ret (INR (res, t))` after
finitely many `Tau` steps, then `res` is not `SOME TimeOut`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.Basis.Pure.MlString

macro "closeNoTimeout" : tactic => `(tactic|
  (intro ht
   try simp only [Prod.fst] at ht
   all_goals try split at ht
   all_goals try split at ht
   all_goals try split at ht
   all_goals try split at ht
   all_goals try split at ht
   all_goals try split at ht
   all_goals try split_ifs at ht
   all_goals try split_ifs at ht
   all_goals simp at ht))

private theorem ltreeRetNoTimeout {width : Nat} [NeZero width] {σ : Type}
    {fs : HolFst σ} {n : Nat}
    {p : Option (PanSemResultExact width) × PanBStateFiniteExact width}
    {res : Option (PanSemResultExact width)} {t : PanBStateFiniteExact width}
    (hp : p.1 ≠ some .timeOut)
    (h : holLtree (γ := PanItreePayload width) fs
      (ret (.inr p) : HolPtree width) = (tau^[n]) (ret (.inr (res, t)))) :
    res ≠ some .timeOut := by
  rw [holLtreeRet] at h
  have hx : (.inr p : PanItreePayload width) = .inr (res, t) :=
    tauIterRetEq (a := 0) (b := n) (by simpa using h)
  have hpair : p = (res, t) := by
    injection hx
  rw [hpair] at hp
  exact hp

private theorem tauTauRetNoTimeout {width : Nat} [NeZero width]
    {n : Nat}
    {p : Option (PanSemResultExact width) × PanBStateFiniteExact width}
    {res : Option (PanSemResultExact width)} {t : PanBStateFiniteExact width}
    (hp : p.1 ≠ some .timeOut)
    (h : (tau (tau (ret (.inr p) : HolPtree width)) : HolPtree width) =
      (tau^[n]) (ret (.inr (res, t)))) :
    res ≠ some .timeOut := by
  have h' : (tau^[2]) (ret (.inr p) : HolPtree width) =
      (tau^[n]) (ret (.inr (res, t))) := by
    simpa using h
  have hx : (.inr p : PanItreePayload width) = .inr (res, t) :=
    tauIterRetEq h'
  have hpair : p = (res, t) := by
    injection hx
  rw [hpair] at hp
  exact hp

/-- HOL `nondiv_not_timeout` (`pan_itreeEquivProofScript.sml:381`): a finite
    `Tau` run of the `mrec` tree to `Ret (INR (res, t))` rules out a timeout
    result. The proof is by strong induction on the `Tau` count, mirroring HOL's
    constructor split while using the tagged `holNondivINR` to recover the
    `.inr` shape of every sub-run; the Lean proof is longer than HOL's 131 lines
    because all branch and handler splits are explicit (Lean has no `fs`/`gvs`
    automation). -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_not_timeout" 381
  (words_as_type_indexed_bitvec)]
theorem holNondivNotTimeout {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (n : Nat) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width)
    (h : holLtree (γ := PanItreePayload width) fs
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s) =
      (tau^[n]) (ret (.inr (res, t)))) :
    res ≠ some .timeOut := by
  classical
  have : Nonempty σ := ⟨fs.2⟩
  induction n using Nat.strongRecOn generalizing fs p s res t with
  | ind n ih =>
    cases p with
    | skip =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s (MlString.implode []) (MlString.implode [])).1] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | annot tag text =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s tag text).2.2.2.1] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | «break» =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s (MlString.implode []) (MlString.implode [])).2.1] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | «continue» =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s (MlString.implode []) (MlString.implode [])).2.2.2.2] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | tick =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s (MlString.implode []) (MlString.implode [])).2.2.1] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | «return» value =>
        rw [holMrecReturn (β := HolFfiOutcome ⊕ List (BitVec 8)) value s] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | raise exceptionId value =>
        rw [holMrecRaise (β := HolFfiOutcome ⊕ List (BitVec 8)) exceptionId value s] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | assign kind name value =>
        rw [holMrecAssign (β := HolFfiOutcome ⊕ List (BitVec 8)) kind name value s] at h
        cases hv : evalBStateHOLFinite s value with
        | none =>
            simp only [hv] at h
            refine ltreeRetNoTimeout ?_ h
            closeNoTimeout
        | some value' =>
            simp only [hv] at h
            refine ltreeRetNoTimeout ?_ h
            closeNoTimeout
    | primitive name operation arguments =>
        rw [holMrecPrimitive (β := HolFfiOutcome ⊕ List (BitVec 8)) name operation
          arguments s] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | store destination source =>
        rw [holMrecStore (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source s] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | store32 destination source =>
        rw [holMrecStore32 (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source s] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | storeByte destination source =>
        rw [holMrecStoreByte (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source s] at h
        refine ltreeRetNoTimeout ?_ h
        closeNoTimeout
    | dec name shape initializer body =>
        rw [holMrecDec name shape initializer body s] at h
        cases hi : evalBStateHOLFinite s initializer with
        | none =>
            simp only [hi] at h
            refine ltreeRetNoTimeout ?_ h
            closeNoTimeout
        | some value =>
            simp only [hi] at h
            by_cases hs : shapeEqHOL (shapeOfHOLExact value) shape = true
            · rw [ite_eq_left hs] at h
              cases n with
              | zero =>
                  rw [holLtreeTau] at h
                  exact absurd h.symm (holRetNeTau _ _)
              | succ m =>
                  rw [holLtreeTau, Function.iterate_succ_apply'] at h
                  have hbind := tau_inj_eq h
                  obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                    ltreeBindSplit (fs := fs) (T := hProgMrec
                      (β := HolFfiOutcome ⊕ List (BitVec 8)) body
                      (setVarBState name value s))
                      (K := fun a => ret (.inr (match a with
                        | .inl _ => (some .error, s)
                        | .inr (result, state') =>
                            (result, { state' with
                              locals := PanSemStateFiniteExact.resVarHOLFinite state'.locals
                                (name, s.locals.lookup name) })))) hbind
                  obtain ⟨y, hy⟩ := holNondivINR fs body
                    (setVarBState name value s) n' r' hT
                  rw [hy] at hT hK
                  rcases y with ⟨result, state'⟩
                  have hresSub := ih n' (by omega) fs body
                    (setVarBState name value s) result state' hT
                  dsimp only at hK
                  refine ltreeRetNoTimeout ?_ hK
                  exact hresSub
            · simp only [hs, Bool.false_eq_true, ite_false] at h
              refine ltreeRetNoTimeout ?_ h
              closeNoTimeout
    | seq first second =>
        rw [holMrecSeq first second s] at h
        cases n with
        | zero =>
            rw [holLtreeTau] at h
            exact absurd h.symm (holRetNeTau _ _)
        | succ m =>
            rw [holLtreeTau, Function.iterate_succ_apply'] at h
            have hbind := tau_inj_eq h
            let K : PanItreePayload width → HolPtree width := fun a =>
              match a with
              | .inl _ => ret (.inr (some .error, s))
              | .inr (result, state') =>
                  match result with
                  | none =>
                      tau (holBind
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) second state')
                        (fun a' => ret (.inr (match a' with
                          | .inl _ => (some .error, s)
                          | .inr answer => answer))))
                  | some result => ret (.inr (some result, state'))
            obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
              ltreeBindSplit (fs := fs)
                (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) first s)
                (K := K) hbind
            obtain ⟨y, hy⟩ := holNondivINR fs first s n' r' hT
            rw [hy] at hT hK
            rcases y with ⟨result, state'⟩
            have hresSub := ih n' (by omega) fs first s result state' hT
            cases result with
            | none =>
                try dsimp only at hK
                cases h2 : n'' with
                | zero =>
                    rw [h2, Function.iterate_zero_apply, holLtreeTau] at hK
                    exact absurd hK.symm (holRetNeTau _ _)
                | succ j =>
                    rw [h2, Function.iterate_succ_apply', holLtreeTau] at hK
                    have hbind2 := tau_inj_eq hK
                    obtain ⟨n2, r2, n3, hT2, hK2, hsum2⟩ :=
                      ltreeBindSplit (fs := (fs.1, (holCompFfi fs
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) first s)).2))
                        (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) second state')
                        (K := fun a' => ret (.inr (match a' with
                          | .inl _ => (some .error, s)
                          | .inr answer => answer))) hbind2
                    obtain ⟨y2, hy2⟩ := holNondivINR
                      (fs.1, (holCompFfi fs (hProgMrec
                        (β := HolFfiOutcome ⊕ List (BitVec 8)) first s)).2)
                      second state' n2 r2 hT2
                    rw [hy2] at hT2 hK2
                    rcases y2 with ⟨res2, st2⟩
                    have hres2 := ih n2 (by omega)
                      (fs.1, (holCompFfi fs (hProgMrec
                        (β := HolFfiOutcome ⊕ List (BitVec 8)) first s)).2)
                      second state' res2 st2 hT2
                    dsimp only at hK2
                    refine ltreeRetNoTimeout ?_ hK2
                    exact hres2
            | some result =>
                try dsimp only at hK
                refine ltreeRetNoTimeout ?_ hK
                exact hresSub
    | ite guard thenBranch elseBranch =>
        rw [holMrecIf guard thenBranch elseBranch s] at h
        cases hg : evalBStateHOLFinite s guard with
        | none =>
            simp only [hg] at h
            refine ltreeRetNoTimeout ?_ h
            closeNoTimeout
        | some v =>
            simp only [hg] at h
            cases v with
            | val wv =>
                cases wv with
                | word bits =>
                    dsimp only at h
                    cases n with
                    | zero =>
                        rw [holLtreeTau] at h
                        exact absurd h.symm (holRetNeTau _ _)
                    | succ m =>
                        rw [holLtreeTau, Function.iterate_succ_apply'] at h
                        have hbind := tau_inj_eq h
                        obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                          ltreeBindSplit (fs := fs)
                            (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (if bits ≠ 0 then thenBranch else elseBranch) s)
                            (K := fun a => ret (.inr (match a with
                              | .inl _ => (some .error, s)
                              | .inr answer => answer))) hbind
                        obtain ⟨y, hy⟩ := holNondivINR fs
                          (if bits ≠ 0 then thenBranch else elseBranch) s n' r' hT
                        rw [hy] at hT hK
                        rcases y with ⟨result, state'⟩
                        have hresSub := ih n' (by omega) fs
                          (if bits ≠ 0 then thenBranch else elseBranch) s
                          result state' hT
                        dsimp only at hK
                        refine ltreeRetNoTimeout ?_ hK
                        exact hresSub
            | rStruct fields =>
                refine ltreeRetNoTimeout ?_ h
                closeNoTimeout
            | nStruct name fields =>
                refine ltreeRetNoTimeout ?_ h
                closeNoTimeout
    | «while» guard body =>
        rw [holMrecWhile guard body s] at h
        cases hg : evalBStateHOLFinite s guard with
        | none =>
            simp only [hg] at h
            refine ltreeRetNoTimeout ?_ h
            closeNoTimeout
        | some v =>
            simp only [hg] at h
            cases v with
            | val wv =>
                cases wv with
                | word bits =>
                    dsimp only at h
                    by_cases hz : bits = 0
                    · simp only [ite_eq_left hz] at h
                      refine ltreeRetNoTimeout ?_ h
                      closeNoTimeout
                    · simp only [ite_eq_right hz] at h
                      cases n with
                      | zero =>
                          rw [holLtreeTau] at h
                          exact absurd h.symm (holRetNeTau _ _)
                      | succ m =>
                          rw [holLtreeTau, Function.iterate_succ_apply'] at h
                          have hbind := tau_inj_eq h
                          obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                            ltreeBindSplit (fs := fs)
                              (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                body s)
                              (K := fun a => match a with
                                | .inl _ => ret (.inr (some .error, s))
                                | .inr (result, state') =>
                                    match result with
                                    | none => tau (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (ProgHOL.while guard body) state')
                                    | some .break => ret (.inr (none, state'))
                                    | some .continue =>
                                        tau (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          (ProgHOL.while guard body) state')
                                    | _ => ret (.inr (result, state'))) hbind
                          obtain ⟨y, hy⟩ := holNondivINR fs body s n' r' hT
                          rw [hy] at hT hK
                          rcases y with ⟨result, state'⟩
                          have hresSub := ih n' (by omega) fs body s
                            result state' hT
                          let fsBody : HolFst σ := (fs.1, (holCompFfi fs
                            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) body s)).2)
                          cases result with
                          | none =>
                              dsimp only at hK
                              cases h2 : n'' with
                              | zero =>
                                  rw [h2, Function.iterate_zero_apply, holLtreeTau] at hK
                                  exact absurd hK.symm (holRetNeTau _ _)
                              | succ j =>
                                  rw [h2, Function.iterate_succ_apply', holLtreeTau] at hK
                                  have hjn := tau_inj_eq hK
                                  exact ih j (by omega) fsBody (ProgHOL.while guard body)
                                    state' res t hjn
                          | some res =>
                              cases res with
                              | «break» =>
                                  dsimp only at hK
                                  refine ltreeRetNoTimeout ?_ hK
                                  closeNoTimeout
                              | «continue» =>
                                  dsimp only at hK
                                  cases h2 : n'' with
                                  | zero =>
                                      rw [h2, Function.iterate_zero_apply, holLtreeTau] at hK
                                      exact absurd hK.symm (holRetNeTau _ _)
                                  | succ j =>
                                      rw [h2, Function.iterate_succ_apply', holLtreeTau] at hK
                                      have hjn := tau_inj_eq hK
                                      exact ih j (by omega) fsBody (ProgHOL.while guard body)
                                        state' res t hjn
                              | _ =>
                                  dsimp only at hK
                                  refine ltreeRetNoTimeout ?_ hK
                                  exact hresSub
            | rStruct fields =>
                refine ltreeRetNoTimeout ?_ h
                closeNoTimeout
            | nStruct name fields =>
                refine ltreeRetNoTimeout ?_ h
                closeNoTimeout
    | call callType functionName arguments =>
        rw [holMrecCall callType functionName arguments s] at h
        cases hm : arguments.mapM (evalBStateHOLFinite s) with
        | none =>
            simp only [hm] at h
            refine ltreeRetNoTimeout ?_ h
            closeNoTimeout
        | some args =>
            simp only [hm] at h
            cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL
                s.code functionName args with
            | none =>
                simp only [hl] at h
                refine ltreeRetNoTimeout ?_ h
                closeNoTimeout
            | some entry =>
                obtain ⟨calleeProgram, newLocals, returnShape⟩ := entry
                simp only [hl] at h
                cases n with
                | zero =>
                    rw [holLtreeTau] at h
                    exact absurd h.symm (holRetNeTau _ _)
                | succ m =>
                    rw [holLtreeTau, Function.iterate_succ_apply'] at h
                    have hbind := tau_inj_eq h
                    obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                      ltreeBindSplit (fs := fs)
                        (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram { s with locals := newLocals })
                        (K := fun a => holMrec hProgStep
                          (hHandleCallRet callType returnShape s a)) hbind
                    obtain ⟨y, hy⟩ := holNondivINR fs calleeProgram
                      { s with locals := newLocals } n' r' hT
                    rw [hy] at hT hK
                    rcases y with ⟨result, state'⟩
                    have hresCal := ih n' (by omega) fs calleeProgram
                      { s with locals := newLocals } result state' hT
                    rw [holMrecHandleCallRetLemma callType returnShape s
                      (.inr (result, state'))] at hK
                    cases result with
                    | none =>
                        dsimp only at hK
                        refine ltreeRetNoTimeout ?_ hK
                        closeNoTimeout
                    | some res =>
                        cases res with
                        | returned returnValue =>
                            dsimp only at hK
                            cases hs : shapeEqHOL (shapeOfHOLExact returnValue) returnShape with
                            | false =>
                                simp only [hs, ite_true] at hK
                                refine ltreeRetNoTimeout ?_ hK
                                closeNoTimeout
                            | true =>
                                simp only [hs, Bool.true_eq_false, ite_false] at hK
                                cases callType with
                                | none =>
                                    dsimp only at hK
                                    refine ltreeRetNoTimeout ?_ hK
                                    closeNoTimeout
                                | some inner =>
                                    rcases inner with ⟨kindOpt, handlerOpt⟩
                                    cases kindOpt with
                                    | none =>
                                        dsimp only at hK
                                        refine ltreeRetNoTimeout ?_ hK
                                        closeNoTimeout
                                    | some binding =>
                                        rcases binding with ⟨kind, name⟩
                                        cases hv : isValidValueBState s kind name returnValue with
                                        | true =>
                                            dsimp only at hK
                                            simp only [hv, ite_true] at hK
                                            refine ltreeRetNoTimeout ?_ hK
                                            closeNoTimeout
                                        | false =>
                                            dsimp only at hK
                                            simp only [hv, Bool.false_eq_true, ite_false] at hK
                                            refine ltreeRetNoTimeout ?_ hK
                                            closeNoTimeout
                        | exception eid exn =>
                            dsimp only at hK
                            cases callType with
                            | none =>
                                dsimp only at hK
                                refine ltreeRetNoTimeout ?_ hK
                                closeNoTimeout
                            | some inner =>
                                rcases inner with ⟨kindOpt, handlerOpt⟩
                                cases handlerOpt with
                                | none =>
                                    dsimp only at hK
                                    refine ltreeRetNoTimeout ?_ hK
                                    closeNoTimeout
                                | some handlerInfo =>
                                    rcases handlerInfo with
                                      ⟨handlerId, handlerVar, handlerProgram⟩
                                    dsimp only at hK
                                    by_cases he : eid = handlerId
                                    · rw [ite_eq_left he] at hK
                                      cases hsl : s.eshapes.lookup eid with
                                      | none =>
                                          simp only [hsl] at hK
                                          refine ltreeRetNoTimeout ?_ hK
                                          closeNoTimeout
                                      | some sh =>
                                          rw [hsl] at hK
                                          by_cases hcond :
                                            (shapeEqHOL (shapeOfHOLExact exn) sh = true ∧
                                              isValidValueBState s .local handlerVar exn = true)
                                          · have hc1 := hcond.1
                                            have hc2 := hcond.2
                                            simp only [hc1, hc2, and_true, ite_true] at hK
                                            cases h2 : n'' with
                                            | zero =>
                                                rw [h2, Function.iterate_zero_apply,
                                                  holLtreeTau] at hK
                                                exact absurd hK.symm (holRetNeTau _ _)
                                            | succ j =>
                                                rw [h2, Function.iterate_succ_apply',
                                                  holLtreeTau] at hK
                                                have hbindH := tau_inj_eq hK
                                                obtain ⟨nH, rH, nK, hTH, hKH, hsumH⟩ :=
                                                  ltreeBindSplit (fs := (fs.1, (holCompFfi fs
                                                    (hProgMrec (β :=
                                                      HolFfiOutcome ⊕ List (BitVec 8))
                                                      calleeProgram
                                                      { s with locals := newLocals })).2))
                                                    (T := hProgMrec (β :=
                                                      HolFfiOutcome ⊕ List (BitVec 8))
                                                      handlerProgram
                                                      (setVarBState handlerVar exn
                                                        { state' with locals := s.locals }))
                                                    (K := fun a => holMrec hProgStep
                                                      (ret (.inr (match a with
                                                        | .inl _ => (some .error, state')
                                                        | .inr answer' => answer'))))
                                                    hbindH
                                                obtain ⟨yH, hyH⟩ := holNondivINR
                                                  (fs.1, (holCompFfi fs (hProgMrec
                                                    (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                    calleeProgram
                                                    { s with locals := newLocals })).2)
                                                  handlerProgram
                                                  (setVarBState handlerVar exn
                                                    { state' with locals := s.locals })
                                                  nH rH hTH
                                                rw [hyH] at hTH hKH
                                                rcases yH with ⟨resH, stH⟩
                                                have hresH := ih nH (by omega)
                                                  (fs.1, (holCompFfi fs (hProgMrec
                                                    (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                    calleeProgram
                                                    { s with locals := newLocals })).2)
                                                  handlerProgram
                                                  (setVarBState handlerVar exn
                                                    { state' with locals := s.locals })
                                                  resH stH hTH
                                                dsimp only at hKH
                                                refine ltreeRetNoTimeout ?_ hKH
                                                exact hresH
                                          · simp only [hcond, ite_false] at hK
                                            refine ltreeRetNoTimeout ?_ hK
                                            closeNoTimeout
                                    · rw [ite_eq_right he] at hK
                                      refine ltreeRetNoTimeout ?_ hK
                                      closeNoTimeout
                        | error =>
                            dsimp only at hK
                            refine ltreeRetNoTimeout ?_ hK
                            closeNoTimeout
                        | timeOut =>
                            exact (hresCal rfl).elim
                        | «break» =>
                            dsimp only at hK
                            refine ltreeRetNoTimeout ?_ hK
                            closeNoTimeout
                        | «continue» =>
                            dsimp only at hK
                            refine ltreeRetNoTimeout ?_ hK
                            closeNoTimeout
                        | finalFfi event =>
                            dsimp only at hK
                            refine ltreeRetNoTimeout ?_ hK
                            closeNoTimeout
    | decCall resultVariable shape functionName arguments continuation =>
        rw [holMrecDecCall resultVariable shape functionName arguments continuation s] at h
        cases hm : arguments.mapM (evalBStateHOLFinite s) with
        | none =>
            simp only [hm] at h
            refine ltreeRetNoTimeout ?_ h
            closeNoTimeout
        | some args =>
            simp only [hm] at h
            cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL
                s.code functionName args with
            | none =>
                simp only [hl] at h
                refine ltreeRetNoTimeout ?_ h
                closeNoTimeout
            | some entry =>
                obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
                simp only [hl] at h
                cases n with
                | zero =>
                    rw [holLtreeTau] at h
                    exact absurd h.symm (holRetNeTau _ _)
                | succ m =>
                    rw [holLtreeTau, Function.iterate_succ_apply'] at h
                    have hbind := tau_inj_eq h
                    obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                      ltreeBindSplit (fs := fs)
                        (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram { s with locals := newLocals })
                        (K := fun a => holMrec hProgStep
                          (hHandleDecCallRet resultVariable shape continuation resultShape
                            s a)) hbind
                    obtain ⟨y, hy⟩ := holNondivINR fs calleeProgram
                      { s with locals := newLocals } n' r' hT
                    rw [hy] at hT hK
                    rcases y with ⟨result, state'⟩
                    have hresCal := ih n' (by omega) fs calleeProgram
                      { s with locals := newLocals } result state' hT
                    rw [holMrecHandleDecCallRetLemma resultVariable shape continuation
                      resultShape s (.inr (result, state'))] at hK
                    cases result with
                    | none =>
                        dsimp only at hK
                        refine ltreeRetNoTimeout ?_ hK
                        closeNoTimeout
                    | some res =>
                        cases res with
                        | returned returnValue =>
                            dsimp only at hK
                            by_cases hc :
                                ((shapeEqHOL (shapeOfHOLExact returnValue) shape = true) ∧
                                  (shapeEqHOL (shapeOfHOLExact returnValue) resultShape =
                                    true))
                            · have hc1 := hc.1
                              have hc2 := hc.2
                              simp only [hc1, hc2, and_true, ite_true] at hK
                              cases h2 : n'' with
                              | zero =>
                                  rw [h2, Function.iterate_zero_apply,
                                    holLtreeTau] at hK
                                  exact absurd hK.symm (holRetNeTau _ _)
                              | succ j =>
                                  rw [h2, Function.iterate_succ_apply',
                                    holLtreeTau] at hK
                                  have hbindH := tau_inj_eq hK
                                  obtain ⟨nH, rH, nK, hTH, hKH, hsumH⟩ :=
                                    ltreeBindSplit (fs := (fs.1, (holCompFfi fs
                                      (hProgMrec (β :=
                                        HolFfiOutcome ⊕ List (BitVec 8))
                                        calleeProgram
                                        { s with locals := newLocals })).2))
                                      (T := hProgMrec (β :=
                                        HolFfiOutcome ⊕ List (BitVec 8))
                                        continuation
                                        (setVarBState resultVariable returnValue
                                          { state' with locals := s.locals }))
                                      (K := fun a => holMrec hProgStep
                                        (ret (.inr (match a with
                                          | .inl _ => (some .error, state')
                                          | .inr (result, state'') =>
                                              (result, { state'' with
                                                locals := PanSemStateFiniteExact.resVarHOLFinite
                                                  state''.locals
                                                  (resultVariable,
                                                    s.locals.lookup resultVariable) })))))
                                      hbindH
                                  obtain ⟨yH, hyH⟩ := holNondivINR
                                    (fs.1, (holCompFfi fs (hProgMrec
                                      (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      calleeProgram
                                      { s with locals := newLocals })).2)
                                    continuation
                                    (setVarBState resultVariable returnValue
                                      { state' with locals := s.locals })
                                    nH rH hTH
                                  rw [hyH] at hTH hKH
                                  rcases yH with ⟨resH, stH⟩
                                  have hresH := ih nH (by omega)
                                    (fs.1, (holCompFfi fs (hProgMrec
                                      (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      calleeProgram
                                      { s with locals := newLocals })).2)
                                    continuation
                                    (setVarBState resultVariable returnValue
                                      { state' with locals := s.locals })
                                    resH stH hTH
                                  dsimp only at hKH
                                  refine ltreeRetNoTimeout ?_ hKH
                                  exact hresH
                            · simp only [hc, ite_false] at hK
                              refine ltreeRetNoTimeout ?_ hK
                              closeNoTimeout
                        | error =>
                            dsimp only at hK
                            refine ltreeRetNoTimeout ?_ hK
                            closeNoTimeout
                        | timeOut =>
                            exact (hresCal rfl).elim
                        | «break» =>
                            dsimp only at hK
                            refine ltreeRetNoTimeout ?_ hK
                            closeNoTimeout
                        | «continue» =>
                            dsimp only at hK
                            refine ltreeRetNoTimeout ?_ hK
                            closeNoTimeout
                        | exception exceptionId exceptionValue =>
                            dsimp only at hK
                            refine ltreeRetNoTimeout ?_ hK
                            closeNoTimeout
                        | finalFfi event =>
                            dsimp only at hK
                            refine ltreeRetNoTimeout ?_ hK
                            closeNoTimeout
    | extCall functionName configuration configurationLength array arrayLength =>
        rw [holMrecExtCall functionName configuration configurationLength array
          arrayLength s] at h
        repeat (split at h)
        all_goals
          first
          | (refine ltreeRetNoTimeout ?_ h
             closeNoTimeout)
          | (rw [holLtreeVis] at h
             repeat (split at h)
             all_goals try split_ifs at h
             all_goals
               try dsimp only at h
               try simp only [holMrec_simps_ret, holLtreeTau, holLtreeRet] at h
               refine tauTauRetNoTimeout ?_ h
               closeNoTimeout)
    | shMemLoad operation kind name address =>
        rw [holMrecShMemLoad operation kind name address s] at h
        repeat (split at h)
        all_goals try split_ifs at h
        all_goals
          first
          | (refine ltreeRetNoTimeout ?_ h
             closeNoTimeout)
          | (rw [holLtreeVis] at h
             repeat (split at h)
             all_goals try split_ifs at h
             all_goals
               try dsimp only at h
               try simp only [holMrec_simps_ret, holLtreeTau, holLtreeRet] at h
               refine tauTauRetNoTimeout ?_ h
               closeNoTimeout)
    | shMemStore operation address value =>
        rw [holMrecShMemStore operation address value s] at h
        repeat (split at h)
        all_goals try split_ifs at h
        all_goals
          first
          | (refine ltreeRetNoTimeout ?_ h
             closeNoTimeout)
          | (rw [holLtreeVis] at h
             repeat (split at h)
             all_goals try split_ifs at h
             all_goals
               try dsimp only at h
               try simp only [holMrec_simps_ret, holLtreeTau, holLtreeRet] at h
               refine tauTauRetNoTimeout ?_ h
               closeNoTimeout)

end Flapjack
