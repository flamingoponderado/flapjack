module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Common

@[expose] public section

/-!
# `shareInst` case of `word_removal_lemma`

The shared-memory loads and stores read only fields fixed by `wordStateRel`
and update either the FFI state or flush the state, so both runs return the
same result with related states.
-/

namespace Flapjack.Compiler.Backend.WordElim

open WordSemStateFiniteExact

private theorem shMemLoad_eq_of_hrel {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (hrel : wordStateRel reachable s t) (a : BitVec width) :
    WordSemStateFiniteExact.shMemLoad a t = WordSemStateFiniteExact.shMemLoad a s := by
  have reads := stateRelReads hrel
  simp only [WordSemStateFiniteExact.shMemLoad, reads.shMdomain, reads.ffi]

private theorem shMemLoadByte_eq_of_hrel {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (hrel : wordStateRel reachable s t) (a : BitVec width) :
    WordSemStateFiniteExact.shMemLoadByte a t =
      WordSemStateFiniteExact.shMemLoadByte a s := by
  have reads := stateRelReads hrel
  simp only [WordSemStateFiniteExact.shMemLoadByte, reads.shMdomain, reads.ffi]

private theorem shMemLoad16_eq_of_hrel {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (hrel : wordStateRel reachable s t) (a : BitVec width) :
    WordSemStateFiniteExact.shMemLoad16 a t =
      WordSemStateFiniteExact.shMemLoad16 a s := by
  have reads := stateRelReads hrel
  simp only [WordSemStateFiniteExact.shMemLoad16, reads.shMdomain, reads.ffi]

private theorem shMemLoad32_eq_of_hrel {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (hrel : wordStateRel reachable s t) (a : BitVec width) :
    WordSemStateFiniteExact.shMemLoad32 a t =
      WordSemStateFiniteExact.shMemLoad32 a s := by
  have reads := stateRelReads hrel
  simp only [WordSemStateFiniteExact.shMemLoad32, reads.shMdomain, reads.ffi]

private theorem shMemSetVar_related {width : Nat} [NeZero width] {rw : Nat} [NeZero rw]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F) (hrel : wordStateRel reachable s t)
    (v : Nat) (r : Option (HolFfiResult F))
    (result : Option (WordSemResult rw))
    (newState : WordSemStateFiniteExact width C F)
    (hresErr : result ≠ some .error)
    (h : WordSemStateFiniteExact.shMemSetVar r v s = (result, newState)) :
    ∃ s', WordSemStateFiniteExact.shMemSetVar r v t = (result, s') ∧
      wordStateRel reachable newState s' ∧
      (destResultLoc result : Set Nat) ⊆ sptDomainSet reachable := by
  cases r with
  | none =>
      simp only [WordSemStateFiniteExact.shMemSetVar, Prod.mk.injEq] at h
      exact absurd h.1.symm hresErr
  | some r =>
      cases r with
      | final outcome =>
          simp only [WordSemStateFiniteExact.shMemSetVar, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨flushState true t, ?_, wordStateRel_flushState_true reachable s t hrel,
            by simp [destResultLoc]⟩
          simp only [WordSemStateFiniteExact.shMemSetVar]
      | ret newFfi newBytes =>
          simp only [WordSemStateFiniteExact.shMemSetVar, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hrelFfi := wordStateRel_setFfi reachable s t newFfi hrel
          have hrelVar := wordStateRel_setVar_word reachable { s with ffi := newFfi }
            { t with ffi := newFfi } v (panWordOfBytesHOL false 0 newBytes) hrelFfi
          refine ⟨setVar v (.word (panWordOfBytesHOL false 0 newBytes))
            { t with ffi := newFfi }, ?_, hrelVar, by simp [destResultLoc]⟩
          simp only [WordSemStateFiniteExact.shMemSetVar]

private theorem shareInst_related {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (op : WordMemOp) (v : Nat) (ad : BitVec width)
    (s t : WordSemStateFiniteExact width C F) (hrel : wordStateRel reachable s t)
    (result : Option (WordSemResult width))
    (newState : WordSemStateFiniteExact width C F)
    (hresErr : result ≠ some .error)
    (h : WordSemStateFiniteExact.shareInst op v ad s = (result, newState)) :
    ∃ s', WordSemStateFiniteExact.shareInst op v ad t = (result, s') ∧
      wordStateRel reachable newState s' ∧
      (destResultLoc result : Set Nat) ⊆ sptDomainSet reachable := by
  have reads := stateRelReads hrel
  cases op with
  | load =>
      simp only [WordSemStateFiniteExact.shareInst] at h
      cases hl : shMemLoad ad s with
      | none =>
          simp only [hl, WordSemStateFiniteExact.shMemSetVar, Prod.mk.injEq] at h
          exact absurd h.1.symm hresErr
      | some r =>
          simp only [hl] at h
          obtain ⟨s', hT, hrel', hdest⟩ :=
            shMemSetVar_related reachable s t hrel v (some r) result newState hresErr
              (by simpa only [WordSemStateFiniteExact.shareInst, hl] using h)
          refine ⟨s', ?_, hrel', hdest⟩
          simpa only [WordSemStateFiniteExact.shareInst, shMemLoad_eq_of_hrel reachable s t
            hrel ad, hl] using hT
  | load8 =>
      simp only [WordSemStateFiniteExact.shareInst] at h
      cases hl : WordSemStateFiniteExact.shMemLoadByte ad s with
      | none =>
          simp only [hl, WordSemStateFiniteExact.shMemSetVar, Prod.mk.injEq] at h
          exact absurd h.1.symm hresErr
      | some r =>
          simp only [hl] at h
          obtain ⟨s', hT, hrel', hdest⟩ :=
            shMemSetVar_related reachable s t hrel v (some r) result newState hresErr
              (by simpa only [WordSemStateFiniteExact.shareInst, hl] using h)
          refine ⟨s', ?_, hrel', hdest⟩
          simpa only [WordSemStateFiniteExact.shareInst,
            shMemLoadByte_eq_of_hrel reachable s t hrel ad, hl] using hT
  | load16 =>
      simp only [WordSemStateFiniteExact.shareInst] at h
      cases hl : WordSemStateFiniteExact.shMemLoad16 ad s with
      | none =>
          simp only [hl, WordSemStateFiniteExact.shMemSetVar, Prod.mk.injEq] at h
          exact absurd h.1.symm hresErr
      | some r =>
          simp only [hl] at h
          obtain ⟨s', hT, hrel', hdest⟩ :=
            shMemSetVar_related reachable s t hrel v (some r) result newState hresErr
              (by simpa only [WordSemStateFiniteExact.shareInst, hl] using h)
          refine ⟨s', ?_, hrel', hdest⟩
          simpa only [WordSemStateFiniteExact.shareInst,
            shMemLoad16_eq_of_hrel reachable s t hrel ad, hl] using hT
  | load32 =>
      simp only [WordSemStateFiniteExact.shareInst] at h
      cases hl : WordSemStateFiniteExact.shMemLoad32 ad s with
      | none =>
          simp only [hl, WordSemStateFiniteExact.shMemSetVar, Prod.mk.injEq] at h
          exact absurd h.1.symm hresErr
      | some r =>
          simp only [hl] at h
          obtain ⟨s', hT, hrel', hdest⟩ :=
            shMemSetVar_related reachable s t hrel v (some r) result newState hresErr
              (by simpa only [WordSemStateFiniteExact.shareInst, hl] using h)
          refine ⟨s', ?_, hrel', hdest⟩
          simpa only [WordSemStateFiniteExact.shareInst,
            shMemLoad32_eq_of_hrel reachable s t hrel ad, hl] using hT
  | store =>
      simp only [WordSemStateFiniteExact.shareInst] at h ⊢
      cases hv : getVar v s with
      | none =>
          simp only [hv, Prod.mk.injEq] at h
          exact absurd h.1.symm hresErr
      | some val =>
          cases val with
          | loc block offset =>
              simp only [hv, Prod.mk.injEq] at h
              exact absurd h.1.symm hresErr
          | word w =>
              simp only [hv] at h
              have hvT : getVar v t = some (.word w) := by
                rw [wordStateRel_getVar reachable s t v hrel]
                exact hv
              simp only [WordSemStateFiniteExact.shMemStore] at h
              cases hdom : s.shMdomain ad with
              | false =>
                  simp [hdom] at h
                  exact absurd h.1.symm hresErr
              | true =>
                  simp only [hdom] at h
                  cases hcall : callFFIHOL s.ffi (.sharedMem .mappedWrite) [0]
                      (panWordToBytesHOL w false ++ panWordToBytesHOL ad false) with
                  | final outcome =>
                      simp only [hcall] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hdomT : t.shMdomain ad = true := by
                        rw [reads.shMdomain]
                        exact hdom
                      have hcallT : callFFIHOL t.ffi (.sharedMem .mappedWrite) [0]
                          (panWordToBytesHOL w false ++ panWordToBytesHOL ad false) =
                          .final outcome := by
                        rw [reads.ffi]
                        exact hcall
                      refine ⟨flushState true t, ?_, ?_, by simp [destResultLoc]⟩
                      · simp only [hvT, hdomT, hcallT, ↓reduceIte,
                          WordSemStateFiniteExact.shMemStore]
                      · exact wordStateRel_flushState_true reachable s t hrel
                  | ret newFfi bytes =>
                      simp only [hcall] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hdomT : t.shMdomain ad = true := by
                        rw [reads.shMdomain]
                        exact hdom
                      have hcallT : callFFIHOL t.ffi (.sharedMem .mappedWrite) [0]
                          (panWordToBytesHOL w false ++ panWordToBytesHOL ad false) =
                          .ret newFfi bytes := by
                        rw [reads.ffi]
                        exact hcall
                      refine ⟨{ t with ffi := newFfi }, ?_,
                        wordStateRel_setFfi reachable s t newFfi hrel, by simp [destResultLoc]⟩
                      simp only [hvT, hdomT, hcallT, ↓reduceIte, WordSemStateFiniteExact.shMemStore]
  | store8 =>
      simp only [WordSemStateFiniteExact.shareInst] at h ⊢
      cases hv : getVar v s with
      | none =>
          simp only [hv, Prod.mk.injEq] at h
          exact absurd h.1.symm hresErr
      | some val =>
          cases val with
          | loc block offset =>
              simp only [hv, Prod.mk.injEq] at h
              exact absurd h.1.symm hresErr
          | word w =>
              simp only [hv] at h
              have hvT : getVar v t = some (.word w) := by
                rw [wordStateRel_getVar reachable s t v hrel]
                exact hv
              simp only [WordSemStateFiniteExact.shMemStoreByte] at h
              cases hdom : s.shMdomain (riscvByteAlignHOL ad) with
              | false =>
                  simp [hdom] at h
                  exact absurd h.1.symm hresErr
              | true =>
                  simp only [hdom] at h
                  cases hcall : callFFIHOL s.ffi (.sharedMem .mappedWrite) [1]
                      ([getByteHOL8 0 w false] ++ panWordToBytesHOL ad false) with
                  | final outcome =>
                      simp only [hcall] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hdomT : t.shMdomain (riscvByteAlignHOL ad) = true := by
                        rw [reads.shMdomain]
                        exact hdom
                      have hcallT : callFFIHOL t.ffi (.sharedMem .mappedWrite) [1]
                          ([getByteHOL8 0 w false] ++ panWordToBytesHOL ad false) =
                          .final outcome := by
                        rw [reads.ffi]
                        exact hcall
                      refine ⟨flushState true t, ?_, ?_, by simp [destResultLoc]⟩
                      · simp only [hvT, hdomT, hcallT, ↓reduceIte,
                          WordSemStateFiniteExact.shMemStoreByte]
                      · exact wordStateRel_flushState_true reachable s t hrel
                  | ret newFfi bytes =>
                      simp only [hcall] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hdomT : t.shMdomain (riscvByteAlignHOL ad) = true := by
                        rw [reads.shMdomain]
                        exact hdom
                      have hcallT : callFFIHOL t.ffi (.sharedMem .mappedWrite) [1]
                          ([getByteHOL8 0 w false] ++ panWordToBytesHOL ad false) =
                          .ret newFfi bytes := by
                        rw [reads.ffi]
                        exact hcall
                      refine ⟨{ t with ffi := newFfi }, ?_,
                        wordStateRel_setFfi reachable s t newFfi hrel, by simp [destResultLoc]⟩
                      simp only [hvT, hdomT, hcallT, ↓reduceIte,
                        WordSemStateFiniteExact.shMemStoreByte]
  | store16 =>
      simp only [WordSemStateFiniteExact.shareInst] at h ⊢
      cases hv : getVar v s with
      | none =>
          simp only [hv, Prod.mk.injEq] at h
          exact absurd h.1.symm hresErr
      | some val =>
          cases val with
          | loc block offset =>
              simp only [hv, Prod.mk.injEq] at h
              exact absurd h.1.symm hresErr
          | word w =>
              simp only [hv] at h
              have hvT : getVar v t = some (.word w) := by
                rw [wordStateRel_getVar reachable s t v hrel]
                exact hv
              simp only [WordSemStateFiniteExact.shMemStore16] at h
              cases hdom : s.shMdomain (riscvByteAlignHOL ad) with
              | false =>
                  simp [hdom] at h
                  exact absurd h.1.symm hresErr
              | true =>
                  simp only [hdom] at h
                  cases hcall : callFFIHOL s.ffi (.sharedMem .mappedWrite) [2]
                      ((panWordToBytesHOL w false).take 2 ++ panWordToBytesHOL ad false) with
                  | final outcome =>
                      simp only [hcall] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hdomT : t.shMdomain (riscvByteAlignHOL ad) = true := by
                        rw [reads.shMdomain]
                        exact hdom
                      have hcallT : callFFIHOL t.ffi (.sharedMem .mappedWrite) [2]
                          ((panWordToBytesHOL w false).take 2 ++ panWordToBytesHOL ad false) =
                          .final outcome := by
                        rw [reads.ffi]
                        exact hcall
                      refine ⟨flushState true t, ?_, ?_, by simp [destResultLoc]⟩
                      · simp only [hvT, hdomT, hcallT, ↓reduceIte,
                          WordSemStateFiniteExact.shMemStore16]
                      · exact wordStateRel_flushState_true reachable s t hrel
                  | ret newFfi bytes =>
                      simp only [hcall] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hdomT : t.shMdomain (riscvByteAlignHOL ad) = true := by
                        rw [reads.shMdomain]
                        exact hdom
                      have hcallT : callFFIHOL t.ffi (.sharedMem .mappedWrite) [2]
                          ((panWordToBytesHOL w false).take 2 ++ panWordToBytesHOL ad false) =
                          .ret newFfi bytes := by
                        rw [reads.ffi]
                        exact hcall
                      refine ⟨{ t with ffi := newFfi }, ?_,
                        wordStateRel_setFfi reachable s t newFfi hrel, by simp [destResultLoc]⟩
                      simp only [hvT, hdomT, hcallT, ↓reduceIte,
                        WordSemStateFiniteExact.shMemStore16]
  | store32 =>
      simp only [WordSemStateFiniteExact.shareInst] at h ⊢
      cases hv : getVar v s with
      | none =>
          simp only [hv, Prod.mk.injEq] at h
          exact absurd h.1.symm hresErr
      | some val =>
          cases val with
          | loc block offset =>
              simp only [hv, Prod.mk.injEq] at h
              exact absurd h.1.symm hresErr
          | word w =>
              simp only [hv] at h
              have hvT : getVar v t = some (.word w) := by
                rw [wordStateRel_getVar reachable s t v hrel]
                exact hv
              simp only [WordSemStateFiniteExact.shMemStore32] at h
              cases hdom : s.shMdomain (riscvByteAlignHOL ad) with
              | false =>
                  simp [hdom] at h
                  exact absurd h.1.symm hresErr
              | true =>
                  simp only [hdom] at h
                  cases hcall : callFFIHOL s.ffi (.sharedMem .mappedWrite) [4]
                      ((panWordToBytesHOL w false).take 4 ++ panWordToBytesHOL ad false) with
                  | final outcome =>
                      simp only [hcall] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hdomT : t.shMdomain (riscvByteAlignHOL ad) = true := by
                        rw [reads.shMdomain]
                        exact hdom
                      have hcallT : callFFIHOL t.ffi (.sharedMem .mappedWrite) [4]
                          ((panWordToBytesHOL w false).take 4 ++ panWordToBytesHOL ad false) =
                          .final outcome := by
                        rw [reads.ffi]
                        exact hcall
                      refine ⟨flushState true t, ?_, ?_, by simp [destResultLoc]⟩
                      · simp only [hvT, hdomT, hcallT, ↓reduceIte,
                          WordSemStateFiniteExact.shMemStore32]
                      · exact wordStateRel_flushState_true reachable s t hrel
                  | ret newFfi bytes =>
                      simp only [hcall] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hdomT : t.shMdomain (riscvByteAlignHOL ad) = true := by
                        rw [reads.shMdomain]
                        exact hdom
                      have hcallT : callFFIHOL t.ffi (.sharedMem .mappedWrite) [4]
                          ((panWordToBytesHOL w false).take 4 ++ panWordToBytesHOL ad false) =
                          .ret newFfi bytes := by
                        rw [reads.ffi]
                        exact hcall
                      refine ⟨{ t with ffi := newFfi }, ?_,
                        wordStateRel_setFfi reachable s t newFfi hrel, by simp [destResultLoc]⟩
                      simp only [hvT, hdomT, hcallT, ↓reduceIte,
                        WordSemStateFiniteExact.shMemStore32]

theorem wordRemoval_ShareInst {width : Nat} [NeZero width] {C : Type} {F : Type}
    (op : WordMemOp) (v : Nat) (exp : WordLangExpHOL (BitVec width))
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.shareInst op v exp) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  cases hw : wordExp s exp with
  | none =>
      simp only [hw, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some w =>
      cases w with
      | loc block offset =>
          simp only [hw, Prod.mk.injEq] at hEval
          exact absurd hEval.1.symm hresErr
      | word ad =>
          simp only [hw] at hEval
          obtain ⟨s', hshareT, hrel', hdest⟩ := shareInst_related reachable op v ad
            s removedState hrel result newState hresErr hEval
          refine ⟨s', ?_, hrel', hdest⟩
          simpa only [hw] using hshareT

end Flapjack.Compiler.Backend.WordElim
