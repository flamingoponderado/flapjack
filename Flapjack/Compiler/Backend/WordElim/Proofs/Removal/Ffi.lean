module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Common

@[expose] public section

/-!
# `FFI` case of `word_removal_lemma`

The external-call clause cuts the locals, reads the two byte arrays from memory,
calls the FFI oracle and either flushes the state or installs the returned
bytes, a fresh locals tree, empty FP registers and the new FFI state.  The
cut tree stays inside the old locals and `write_bytearray` adds no new memory
locations, so the state relation is preserved.
-/

namespace Flapjack.Compiler.Backend.WordElim

open WordSemStateFiniteExact

private theorem cutName_eq_inter {width : Nat} [NeZero width]
    (nameSet : Spt Unit) (locals : Spt (WordLocW width))
    (e : Spt (WordLocW width))
    (h : wordSemCutNames nameSet locals = some e) :
    e = sptInter locals nameSet := by
  unfold wordSemCutNames at h
  split at h
  · simp only [Option.some.injEq] at h
    exact h.symm
  · simp at h

private theorem cutEnv_getLocals_subset {width : Nat} [NeZero width]
    (names : WordLangCutsetsHOL) (locals : Spt (WordLocW width))
    (env : Spt (WordLocW width))
    (h : wordSemCutEnv names locals = some env) :
    sptDomainSet (getLocals env) ⊆ sptDomainSet (getLocals locals) := by
  unfold wordSemCutEnv at h
  cases hce : wordSemCutEnvs names locals with
  | none => simp [hce] at h
  | some pair =>
      rcases pair with ⟨e1, e2⟩
      simp only [hce, Option.some.injEq] at h
      subst h
      unfold wordSemCutEnvs at hce
      cases hc1 : wordSemCutNames names.1 locals with
      | none => simp [hc1] at hce
      | some f1 =>
          cases hc2 : wordSemCutNames names.2 locals with
          | none => simp [hc1, hc2] at hce
          | some f2 =>
              simp only [hc1, hc2, Option.some.injEq, Prod.mk.injEq] at hce
              rcases hce with ⟨rfl, rfl⟩
              have hf1 := cutName_eq_inter names.1 locals f1 hc1
              have hf2 := cutName_eq_inter names.2 locals f2 hc2
              rw [hf1, hf2] at *
              intro loc hloc
              have hone := getLocals_union_subset
                (sptInter locals names.2) (sptInter locals names.1) hloc
              change sptMem loc (sptUnion (getLocals (sptInter locals names.2))
                (getLocals (sptInter locals names.1))) at hone
              rw [sptMem_sptUnion] at hone
              rcases hone with h2 | h1
              · exact getLocals_inter_subset locals names.2 h2
              · exact getLocals_inter_subset locals names.1 h1

private theorem wordStateRel_ffiUpdate {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F)
    (env : Spt (WordLocW width)) (newFfi : HolFfiState F)
    (newMS newMT : BitVec width → WordLocW width)
    (hrel : wordStateRel reachable s t)
    (hmemEq : newMT = newMS)
    (hMemSubset : sptDomainSet (getMemory newMS s.mdomain) ⊆
      sptDomainSet reachable)
    (hLocalsSubset : sptDomainSet (getLocals env) ⊆ sptDomainSet reachable) :
    wordStateRel reachable
      ({ s with
          memory := newMS
          locals := env
          fpRegs := HolFiniteMapExact.empty
          ffi := newFfi } : WordSemStateFiniteExact width C F)
      ({ t with
          memory := newMT
          locals := env
          fpRegs := HolFiniteMapExact.empty
          ffi := newFfi } : WordSemStateFiniteExact width C F) := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨_, _, hstore, hstack, _, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, _, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  refine ⟨rfl, rfl, hstore, hstack, ?_, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, rfl, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  · exact hmemEq
  · intro n hn
    have hn' : n ∈ sptDomainSet (findLocState
        ({ s with
          memory := newMS
          locals := env
          fpRegs := HolFiniteMapExact.empty
          ffi := newFfi } : WordSemStateFiniteExact width C F)) := hn
    rw [domain_findLocState] at hn'
    dsimp only at hn'
    rcases hn' with ((hgl | hgs) | hgk) | hgm
    · exact (sptDomainSet_mem reachable n).mp
        (hLocalsSubset ((sptDomainSet_mem (getLocals env) n).mpr hgl))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inr hgs)))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inr hgk))
    · exact (sptDomainSet_mem reachable n).mp
        (hMemSubset ((sptDomainSet_mem (getMemory newMS s.mdomain) n).mpr hgm))

private theorem memLoadByte_eq_of_hrel {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F) (hrel : wordStateRel reachable s t) :
    memLoadByteAuxExact t.memory t.mdomain t.be = memLoadByteAuxExact s.memory s.mdomain s.be := by
  have reads := stateRelReads hrel
  simp only [reads.memory, reads.mdomain, reads.be]

theorem wordRemoval_FFI {width : Nat} [NeZero width] {C : Type} {F : Type}
    (ffiIndex : Flapjack.Basis.Pure.MlString.MlString)
    (ptr1 len1 ptr2 len2 : Nat) (names : WordLangCutsetsHOL)
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F)
      (.ffi ffiIndex ptr1 len1 ptr2 len2 names) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  have reads := stateRelReads hrel
  rw [WordSemStateFiniteExact.evaluate] at hEval
  cases h1 : getVar len1 s with
  | none =>
      simp only [h1, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some v1 =>
      cases v1 with
      | loc block offset =>
          simp only [h1, Prod.mk.injEq] at hEval
          exact absurd hEval.1.symm hresErr
      | word w =>
          cases h2 : getVar ptr1 s with
          | none =>
              simp only [h1, h2, Prod.mk.injEq] at hEval
              exact absurd hEval.1.symm hresErr
          | some v2 =>
              cases v2 with
              | loc block offset =>
                  simp only [h1, h2, Prod.mk.injEq] at hEval
                  exact absurd hEval.1.symm hresErr
              | word w2 =>
                  cases h3 : getVar len2 s with
                  | none =>
                      simp only [h1, h2, h3, Prod.mk.injEq] at hEval
                      exact absurd hEval.1.symm hresErr
                  | some v3 =>
                      cases v3 with
                      | loc block offset =>
                          simp only [h1, h2, h3, Prod.mk.injEq] at hEval
                          exact absurd hEval.1.symm hresErr
                      | word w3 =>
                          cases h4 : getVar ptr2 s with
                          | none =>
                              simp only [h1, h2, h3, h4, Prod.mk.injEq] at hEval
                              exact absurd hEval.1.symm hresErr
                          | some v4 =>
                              cases v4 with
                              | loc block offset =>
                                  simp only [h1, h2, h3, h4, Prod.mk.injEq] at hEval
                                  exact absurd hEval.1.symm hresErr
                              | word w4 =>
                                  simp only [h1, h2, h3, h4] at hEval
                                  cases hcut : wordSemCutEnv names s.locals with
                                  | none =>
                                      simp only [hcut, Prod.mk.injEq] at hEval
                                      exact absurd hEval.1.symm hresErr
                                  | some env =>
                                      simp only [hcut] at hEval
                                      cases hr1 : readBytearrayWordHOL w2 w.toNat
                                          (memLoadByteAuxExact s.memory s.mdomain s.be) with
                                      | none =>
                                          simp only [hr1, Prod.mk.injEq] at hEval
                                          exact absurd hEval.1.symm hresErr
                                      | some bytes =>
                                          cases hr2 : readBytearrayWordHOL w4 w3.toNat
                                              (memLoadByteAuxExact s.memory s.mdomain s.be) with
                                          | none =>
                                              simp only [hr1, hr2, Prod.mk.injEq] at hEval
                                              exact absurd hEval.1.symm hresErr
                                          | some bytes2 =>
                                              simp only [hr1, hr2] at hEval
                                              cases hcall : callFFIHOL s.ffi
                                                  (.extCall ffiIndex) bytes bytes2 with
                                              | final outcome =>
                                                  simp only [hcall, Prod.mk.injEq] at hEval
                                                  rcases hEval with ⟨rfl, rfl⟩
                                                  have h1T : getVar len1 removedState =
                                                      some (.word w) := by
                                                    rw [wordStateRel_getVar reachable s removedState
                                                      len1 hrel]
                                                    exact h1
                                                  have h2T : getVar ptr1 removedState =
                                                      some (.word w2) := by
                                                    rw [wordStateRel_getVar reachable s removedState
                                                      ptr1 hrel]
                                                    exact h2
                                                  have h3T : getVar len2 removedState =
                                                      some (.word w3) := by
                                                    rw [wordStateRel_getVar reachable s removedState
                                                      len2 hrel]
                                                    exact h3
                                                  have h4T : getVar ptr2 removedState =
                                                      some (.word w4) := by
                                                    rw [wordStateRel_getVar reachable s removedState
                                                      ptr2 hrel]
                                                    exact h4
                                                  have hcutT : wordSemCutEnv names
                                                      removedState.locals = some env := by
                                                    simpa only [reads.locals] using hcut
                                                  have hr1T : readBytearrayWordHOL w2 w.toNat
                                                      (memLoadByteAuxExact removedState.memory
                                                        removedState.mdomain removedState.be) =
                                                      some bytes := by
                                                    rw [memLoadByte_eq_of_hrel reachable s
                                                      removedState hrel]
                                                    exact hr1
                                                  have hr2T : readBytearrayWordHOL w4 w3.toNat
                                                      (memLoadByteAuxExact removedState.memory
                                                        removedState.mdomain removedState.be) =
                                                      some bytes2 := by
                                                    rw [memLoadByte_eq_of_hrel reachable s
                                                      removedState hrel]
                                                    exact hr2
                                                  have hcallT : callFFIHOL removedState.ffi
                                                      (.extCall ffiIndex) bytes bytes2 =
                                                      .final outcome := by
                                                    rw [reads.ffi]
                                                    exact hcall
                                                  have hEvalT : evaluate
                                                      (.ffi ffiIndex ptr1 len1 ptr2 len2 names)
                                                      removedState =
                                                      (some (.finalFfi outcome),
                                                        flushState true removedState) := by
                                                    rw [WordSemStateFiniteExact.evaluate]
                                                    simp only [h1T, h2T, h3T, h4T, hcutT,
                                                      hr1T, hr2T, hcallT]
                                                  refine ⟨flushState true removedState, hEvalT,
                                                    ?_, ?_⟩
                                                  · exact wordStateRel_flushState_true reachable
                                                      s removedState hrel
                                                  · simp [destResultLoc]
                                              | ret newFfi newBytes =>
                                                  simp only [hcall, Prod.mk.injEq] at hEval
                                                  rcases hEval with ⟨rfl, rfl⟩
                                                  have h1T : getVar len1 removedState =
                                                      some (.word w) := by
                                                    rw [wordStateRel_getVar reachable s removedState
                                                      len1 hrel]
                                                    exact h1
                                                  have h2T : getVar ptr1 removedState =
                                                      some (.word w2) := by
                                                    rw [wordStateRel_getVar reachable s removedState
                                                      ptr1 hrel]
                                                    exact h2
                                                  have h3T : getVar len2 removedState =
                                                      some (.word w3) := by
                                                    rw [wordStateRel_getVar reachable s removedState
                                                      len2 hrel]
                                                    exact h3
                                                  have h4T : getVar ptr2 removedState =
                                                      some (.word w4) := by
                                                    rw [wordStateRel_getVar reachable s removedState
                                                      ptr2 hrel]
                                                    exact h4
                                                  have hcutT : wordSemCutEnv names
                                                      removedState.locals = some env := by
                                                    simpa only [reads.locals] using hcut
                                                  have hr1T : readBytearrayWordHOL w2 w.toNat
                                                      (memLoadByteAuxExact removedState.memory
                                                        removedState.mdomain removedState.be) =
                                                      some bytes := by
                                                    rw [memLoadByte_eq_of_hrel reachable s
                                                      removedState hrel]
                                                    exact hr1
                                                  have hr2T : readBytearrayWordHOL w4 w3.toNat
                                                      (memLoadByteAuxExact removedState.memory
                                                        removedState.mdomain removedState.be) =
                                                      some bytes2 := by
                                                    rw [memLoadByte_eq_of_hrel reachable s
                                                      removedState hrel]
                                                    exact hr2
                                                  have hcallT : callFFIHOL removedState.ffi
                                                      (.extCall ffiIndex) bytes bytes2 =
                                                      .ret newFfi newBytes := by
                                                    rw [reads.ffi]
                                                    exact hcall
                                                  let newMS := writeBytearrayExact w4 newBytes
                                                    s.memory s.mdomain s.be
                                                  let newMT := writeBytearrayExact w4 newBytes
                                                    removedState.memory removedState.mdomain
                                                    removedState.be
                                                  have hmemEq : newMT = newMS := by
                                                    simp only [newMT, newMS, reads.memory,
                                                      reads.mdomain, reads.be]
                                                  let rState : WordSemStateFiniteExact width C F :=
                                                    ({ removedState with
                                                      memory := newMT
                                                      locals := env
                                                      fpRegs := HolFiniteMapExact.empty
                                                      ffi := newFfi } :
                                                        WordSemStateFiniteExact width C F)
                                                  have hEvalT : evaluate
                                                      (.ffi ffiIndex ptr1 len1 ptr2 len2 names)
                                                      removedState = (none, rState) := by
                                                    rw [WordSemStateFiniteExact.evaluate]
                                                    simp only [h1T, h2T, h3T, h4T, hcutT,
                                                      hr1T, hr2T, hcallT, newMT, rState]
                                                  have hmemDom : sptDomainSet (getMemory s.memory
                                                      s.mdomain) ⊆ sptDomainSet reachable := by
                                                    intro n hn
                                                    have hmem : sptMem n (getMemory s.memory
                                                        s.mdomain) :=
                                                      (sptDomainSet_mem _ n).mp hn
                                                    exact (sptDomainSet_mem reachable n).mp
                                                      (wordStateRel_domain hrel n (by
                                                        show n ∈ sptDomainSet (findLocState s)
                                                        rw [domain_findLocState s]
                                                        exact Or.inr hmem))
                                                  have hMemSubset :=
                                                    getMemory_writeBytearrayExact_subset
                                                      s.memory s.mdomain reachable w4 newBytes
                                                      s.be hmemDom
                                                  have hLocalsFromCut :=
                                                    cutEnv_getLocals_subset names s.locals env hcut
                                                  have hLocalsSubset :
                                                      sptDomainSet (getLocals env) ⊆
                                                        sptDomainSet reachable := by
                                                    intro n hn
                                                    have hmem : sptMem n (getLocals env) :=
                                                      (sptDomainSet_mem _ n).mp hn
                                                    have hmemLocal :
                                                        sptMem n (getLocals s.locals) :=
                                                      (sptDomainSet_mem _ n).mp
                                                        (hLocalsFromCut ((sptDomainSet_mem _ n).mpr
                                                          hmem))
                                                    exact (sptDomainSet_mem reachable n).mp
                                                      (wordStateRel_domain hrel n (by
                                                        show n ∈ sptDomainSet (findLocState s)
                                                        rw [domain_findLocState s]
                                                        exact Or.inl (Or.inl (Or.inl hmemLocal))))
                                                  have hrel' := wordStateRel_ffiUpdate reachable s
                                                    removedState env newFfi newMS newMT hrel
                                                    hmemEq hMemSubset hLocalsSubset
                                                  refine ⟨rState, hEvalT, ?_, ?_⟩
                                                  · simpa only [newMS, rState] using hrel'
                                                  · simp [destResultLoc]

end Flapjack.Compiler.Backend.WordElim
