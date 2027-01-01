module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Common

@[expose] public section

/-!
# Recursive control cases of `word_removal_lemma`

The `mustTerminate`, `seq` and `ite` cases, each stated as an instance of
`removalPost` with exactly the matching `evaluate_ind` induction hypotheses.
-/

namespace Flapjack.Compiler.Backend.WordElim

open WordSemStateFiniteExact

private theorem wordSemCutNames_ln {α β : Type} (env : Spt β) :
    wordSemCutNames (.ln : Spt α) env = some (.ln : Spt β) := by
  unfold wordSemCutNames
  have hsub : LoopSemStateFiniteExact.sptSubsetLive (.ln : Spt α) env := by
    intro key hkey
    exact absurd hkey (sptMem_ln key)
  have hinter : sptInter env (.ln : Spt α) = (.ln : Spt β) := by
    cases env with
    | ln => simp [sptInter]
    | ls _ => simp [sptInter]
    | bn _ _ => simp [sptInter]
    | bs _ _ _ => simp [sptInter]
  rw [ite_eq_left hsub, hinter]

private theorem cutState_loop_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    (names : WordLangNumSetHOL) (s : WordSemStateFiniteExact width C F) :
    WordSemStateFiniteExact.cutState (names, .ln) s =
      match wordSemCutNames names s.locals with
      | some e => some { s with locals := e }
      | none => none := by
  unfold WordSemStateFiniteExact.cutState wordSemCutEnv wordSemCutEnvs
  rw [wordSemCutNames_ln (α := Unit) (β := WordLocW width) s.locals]
  cases wordSemCutNames names s.locals with
  | none => rfl
  | some e => simp only [sptUnion]

private theorem wordStateRel_setLocals {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (e : Spt (WordLocW width)) (hrel : wordStateRel reachable s t)
    (hsub : sptDomainSet (getLocals e) ⊆ sptDomainSet (getLocals s.locals)) :
    wordStateRel reachable { s with locals := e } { t with locals := e } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  refine ⟨rfl, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  intro n hn
  have hn' : n ∈ sptDomainSet (findLocState { s with locals := e }) := hn
  rw [domain_findLocState] at hn'
  dsimp only at hn'
  rcases hn' with ((hgl | hgs) | hgk) | hgm
  · exact hdomain n (by
      show n ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inl (Or.inl
        (hsub ((sptDomainSet_mem (getLocals e) n).mpr hgl)))))
  · exact hdomain n (by
      show n ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inl (Or.inr hgs)))
  · exact hdomain n (by
      show n ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inr hgk))
  · exact hdomain n (by
      show n ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inr hgm)

private theorem cutState_loop_related {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {names : WordLangNumSetHOL}
    {s t : WordSemStateFiniteExact width C F}
    (hrel : wordStateRel reachable s t)
    {v : WordSemStateFiniteExact width C F}
    (hcut : WordSemStateFiniteExact.cutState (names, .ln) s = some v) :
    ∃ e, wordSemCutNames names s.locals = some e ∧
      v = { s with locals := e } ∧
      WordSemStateFiniteExact.cutState (names, .ln) t = some { t with locals := e } ∧
      wordStateRel reachable v { t with locals := e } := by
  rw [cutState_loop_eq] at hcut
  cases hc : wordSemCutNames names s.locals with
  | none =>
      simp only [hc] at hcut
      simp at hcut
  | some e =>
      simp only [hc, Option.some.injEq] at hcut
      have hv : v = { s with locals := e } := hcut.symm
      have hlocals := wordStateRel_locals_eq hrel
      have he : e = sptInter s.locals names := by
        have h := hc
        unfold wordSemCutNames at h
        split at h
        · simp only [Option.some.injEq] at h
          exact h.symm
        · simp at h
      have hcutT : WordSemStateFiniteExact.cutState (names, .ln) t =
          some { t with locals := e } := by
        rw [cutState_loop_eq, hlocals, hc]
      refine ⟨e, rfl, hv, hcutT, ?_⟩
      rw [hv]
      have hsub : sptDomainSet (getLocals e) ⊆ sptDomainSet (getLocals s.locals) := by
        rw [he]
        exact getLocals_inter_subset s.locals names
      exact wordStateRel_setLocals e hrel hsub

private theorem destResultLoc_exitLoop_subset {width : Nat} [NeZero width] {S : Set Nat}
    {res : Option (WordSemResult width)}
    (h : (destResultLoc res : Set Nat) ⊆ S) :
    (destResultLoc (wordSemExitLoop res) : Set Nat) ⊆ S := by
  intro x hx
  cases res with
  | none => exact h hx
  | some r =>
      cases r with
      | «break» k =>
          simp only [wordSemExitLoop, destResultLoc, Set.mem_ofPred_eq] at hx
      | «continue» k =>
          simp only [wordSemExitLoop, destResultLoc, Set.mem_ofPred_eq] at hx
      | result v vs => exact h hx
      | exception v p => exact h hx
      | timeOut => exact h hx
      | notEnoughSpace => exact h hx
      | finalFfi e => exact h hx
      | error => exact h hx

private theorem exitLoop_goal {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {res : Option (WordSemResult width)}
    {s1 s1' newState : WordSemStateFiniteExact width C F}
    {result : Option (WordSemResult width)}
    (hEval : (wordSemExitLoop res, s1) = (result, newState))
    (hrel : wordStateRel reachable s1 s1')
    (hdest : (destResultLoc res : Set Nat) ⊆ sptDomainSet reachable) :
    ∃ s, (wordSemExitLoop res, s1') = (result, s) ∧
      wordStateRel reachable newState s ∧
      (destResultLoc result : Set Nat) ⊆ sptDomainSet reachable := by
  simp only [Prod.mk.injEq] at hEval
  rcases hEval with ⟨hres, hstate⟩
  refine ⟨s1', ?_, ?_, ?_⟩
  · rw [← hres]
  · rw [← hstate]
    exact hrel
  · rw [← hres]
    exact destResultLoc_exitLoop_subset hdest

theorem wordRemoval_MustTerminate {width : Nat} [NeZero width] {C : Type} {F : Type}
    (p : WordLangProgHOL (BitVec width)) (s : WordSemStateFiniteExact width C F)
    (ih : s.termdep ≠ 0 →
      removalPost (width := width) (C := C) (F := F) p
        { s with clock := wordSemMustTerminateLimit width, termdep := s.termdep - 1 }) :
    removalPost (width := width) (C := C) (F := F) (.mustTerminate p) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  have ht := (evaluate_def_rebound (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.1
  rw [ht s] at hEval
  by_cases hz : s.termdep = 0
  · rw [ite_eq_left hz] at hEval
    simp only [Prod.mk.injEq] at hEval
    exact absurd hEval.1.symm hresErr
  · rw [ite_eq_right hz] at hEval
    cases hevS : evaluate p
        ({ s with
          clock := wordSemMustTerminateLimit width
          termdep := s.termdep - 1 } : WordSemStateFiniteExact width C F) with
    | mk res s1 =>
        simp only [hevS] at hEval
        have hresNotTO : res ≠ some .timeOut := by
          intro h
          rw [h] at hEval
          simp only [Prod.mk.injEq] at hEval
          exact hresErr hEval.1.symm
        simp only [Prod.mk.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        have hniP : noInstallSubprogsHOL p = true := by
          simpa only [noInstallSubprogsHOL, notCreatedSubprogsWithMemOp,
            Bool.and_eq_true, true_and] using hni
        have hdomainP : sptDomainSet (findWordRef p) ⊆ sptDomainSet reachable := by
          exact hdomain
        have hrelInner : wordStateRel reachable
            ({ s with
              clock := wordSemMustTerminateLimit width
              termdep := s.termdep - 1 } : WordSemStateFiniteExact width C F)
            ({ removedState with
              clock := wordSemMustTerminateLimit width
              termdep := removedState.termdep - 1 } :
                WordSemStateFiniteExact width C F) := by
          have hct := wordStateRel_setClockTermdep reachable s removedState
            (wordSemMustTerminateLimit width) (s.termdep - 1) hrel
          simpa only [wordStateRel_termdep_eq hrel] using hct
        have hgcInner : gcNoNewLocs
            ({ s with
              clock := wordSemMustTerminateLimit width
              termdep := s.termdep - 1 } :
                WordSemStateFiniteExact width C F).gcFun := hgc
        have hcodeSInner : WordProps.noInstallCode
            ({ s with
              clock := wordSemMustTerminateLimit width
              termdep := s.termdep - 1 } :
                WordSemStateFiniteExact width C F).code := hcodeS
        have hcodeTInner : WordProps.noInstallCode
            ({ removedState with
              clock := wordSemMustTerminateLimit width
              termdep := removedState.termdep - 1 } :
                WordSemStateFiniteExact width C F).code := hcodeT
        have hclosedInner : codeClosed reachable
            ({ s with
              clock := wordSemMustTerminateLimit width
              termdep := s.termdep - 1 } :
                WordSemStateFiniteExact width C F).code := hclosed
        obtain ⟨s', hevT, hrelInner', hdest⟩ :=
          (ih hz) res s1 reachable
            ({ removedState with
              clock := wordSemMustTerminateLimit width
              termdep := removedState.termdep - 1 } :
                WordSemStateFiniteExact width C F)
            ⟨hevS, hresErr, hrelInner, hgcInner, hniP, hcodeSInner, hcodeTInner,
              hdomainP, hclosedInner⟩
        have hzT : removedState.termdep ≠ 0 := by
          rw [wordStateRel_termdep_eq hrel]
          exact hz
        have hEvalT : evaluate (.mustTerminate p) removedState =
            (res, { s' with
              clock := removedState.clock
              termdep := removedState.termdep }) := by
          rw [ht removedState, ite_eq_right hzT]
          simp only [hevT]
        have hrelWrap : wordStateRel reachable
            { s1 with clock := s.clock, termdep := s.termdep }
            { s' with clock := removedState.clock, termdep := removedState.termdep } := by
          have hclock := wordStateRel_clock_eq hrel
          have hterm := wordStateRel_termdep_eq hrel
          have h := wordStateRel_setClockTermdep reachable s1 s' s.clock s.termdep hrelInner'
          simpa only [hclock, hterm] using h
        exact ⟨{ s' with clock := removedState.clock, termdep := removedState.termdep },
          hEvalT, hrelWrap, hdest⟩

theorem wordRemoval_If {width : Nat} [NeZero width] {C : Type} {F : Type}
    (cmp : Cmp) (r1 : Nat) (ri : WordRegImm (BitVec width))
    (c1 c2 : WordLangProgHOL (BitVec width)) (s : WordSemStateFiniteExact width C F)
    (ih1 : ∀ (v3 v4 : Option (WordLocW width)) (x y : WordLocW width) (v : Bool),
      (WordSemStateFiniteExact.getVar r1 s, WordSemStateFiniteExact.getVarImm ri s) =
          (v3, v4) ∧
        v3 = some x ∧ v4 = some y ∧ wordSemWordCmp cmp x y = some v ∧
          v = true →
      removalPost (width := width) (C := C) (F := F) c1 s)
    (ih2 : ∀ (v3 v4 : Option (WordLocW width)) (x y : WordLocW width) (v : Bool),
      (WordSemStateFiniteExact.getVar r1 s, WordSemStateFiniteExact.getVarImm ri s) =
          (v3, v4) ∧
        v3 = some x ∧ v4 = some y ∧ wordSemWordCmp cmp x y = some v ∧
          ¬ v = true →
      removalPost (width := width) (C := C) (F := F) c2 s) :
    removalPost (width := width) (C := C) (F := F) (.ite cmp r1 ri c1 c2) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  simp only [wordStateRel_getVarImm hrel ri] at *
  have hni' := hni
  simp only [noInstallSubprogsHOL, notCreatedSubprogsWithMemOp,
    Bool.and_eq_true] at hni'
  obtain ⟨hni1, hni2⟩ := hni'
  have hdomain1 : sptDomainSet (findWordRef c1) ⊆ sptDomainSet reachable := by
    intro n hn
    apply hdomain
    have hmem : sptMem n (findWordRef c1) := (sptDomainSet_mem _ n).mp hn
    change n ∈ sptDomainSet (findWordRef (.ite cmp r1 ri c1 c2))
    rw [sptDomainSet_mem]
    change sptMem n (sptUnion (findWordRef c1) (findWordRef c2))
    rw [sptMem_sptUnion]
    exact Or.inl hmem
  have hdomain2 : sptDomainSet (findWordRef c2) ⊆ sptDomainSet reachable := by
    intro n hn
    apply hdomain
    have hmem : sptMem n (findWordRef c2) := (sptDomainSet_mem _ n).mp hn
    change n ∈ sptDomainSet (findWordRef (.ite cmp r1 ri c1 c2))
    rw [sptDomainSet_mem]
    change sptMem n (sptUnion (findWordRef c1) (findWordRef c2))
    rw [sptMem_sptUnion]
    exact Or.inr hmem
  cases hv1 : WordSemStateFiniteExact.getVar r1 s with
  | none =>
      simp only [hv1, Prod.mk.injEq] at hEval ⊢
      exact absurd hEval.1.symm hresErr
  | some x =>
      cases hv2 : WordSemStateFiniteExact.getVarImm ri s with
      | none =>
          simp only [hv1, hv2, Prod.mk.injEq] at hEval ⊢
          exact absurd hEval.1.symm hresErr
      | some y =>
          cases hcmp : wordSemWordCmp cmp x y with
          | none =>
              simp only [hv1, hv2, hcmp, Prod.mk.injEq] at hEval ⊢
              exact absurd hEval.1.symm hresErr
          | some b =>
              cases b with
              | true =>
                  simp only [hv1, hv2, hcmp] at hEval ⊢
                  have hpost := ih1 (some x) (some y) x y true
                    ⟨by rw [hv1, hv2], rfl, rfl, hcmp, rfl⟩
                  obtain ⟨s1, hev1T, hrel1, hdest1⟩ :=
                    hpost result newState reachable removedState
                      ⟨hEval, hresErr, hrel, hgc, hni1, hcodeS, hcodeT, hdomain1, hclosed⟩
                  exact ⟨s1, hev1T, hrel1, hdest1⟩
              | false =>
                  simp only [hv1, hv2, hcmp] at hEval ⊢
                  have hpost := ih2 (some x) (some y) x y false
                    ⟨by rw [hv1, hv2], rfl, rfl, hcmp, by decide⟩
                  obtain ⟨s1, hev1T, hrel1, hdest1⟩ :=
                    hpost result newState reachable removedState
                      ⟨hEval, hresErr, hrel, hgc, hni2, hcodeS, hcodeT, hdomain2, hclosed⟩
                  exact ⟨s1, hev1T, hrel1, hdest1⟩

theorem wordRemoval_Loop {width : Nat} [NeZero width] {C : Type} {F : Type}
    (names : WordLangNumSetHOL) (c : WordLangProgHOL (BitVec width))
    (exitNames : WordLangNumSetHOL) (s : WordSemStateFiniteExact width C F)
    (ihCont : ∀ (v : WordSemStateFiniteExact width C F)
      (res : Option (WordSemResult width))
      (s1 : WordSemStateFiniteExact width C F),
      WordSemStateFiniteExact.cutState (names, .ln) s = some v →
      (res, s1) = evaluate c v →
      wordSemContLoop res = true → s1.clock ≠ 0 →
      removalPost (width := width) (C := C) (F := F)
        (.loop names c exitNames) (decClock s1))
    (ihBody : ∀ (v : WordSemStateFiniteExact width C F),
      WordSemStateFiniteExact.cutState (names, .ln) s = some v →
      removalPost (width := width) (C := C) (F := F) c v) :
    removalPost (width := width) (C := C) (F := F) (.loop names c exitNames) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  have hreb := evaluate_def_rebound (width := width) (C := C) (F := F)
  have ht := hreb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [ht s] at hEval
  rw [ht removedState]
  cases hcut : WordSemStateFiniteExact.cutState (names, .ln) s with
  | none =>
      simp only [hcut, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some v =>
      simp only [hcut] at hEval
      obtain ⟨e, hc, hv, hcutT, hrelV⟩ := cutState_loop_related hrel hcut
      subst v
      simp only [hcutT]
      cases hevC : evaluate c { s with locals := e } with
      | mk res s1 =>
          simp only [hevC] at hEval
          have hresErrC : res ≠ some .error := by
            intro hr
            rw [hr] at hEval
            simp only [wordSemContLoop, wordSemExitLoop, Bool.false_eq_true,
              ite_false, Prod.mk.injEq] at hEval
            exact hresErr hEval.1.symm
          have hniC : noInstallSubprogsHOL c = true := by
            have h := hni
            simp only [noInstallSubprogsHOL, notCreatedSubprogsWithMemOp] at h
            exact h
          have hdomainC : sptDomainSet (findWordRef c) ⊆ sptDomainSet reachable := by
            simpa only [findWordRef] using hdomain
          have hcodeSV : WordProps.noInstallCode ({ s with locals := e } :
              WordSemStateFiniteExact width C F).code := hcodeS
          have hcodeTV : WordProps.noInstallCode ({ removedState with locals := e } :
              WordSemStateFiniteExact width C F).code := by
            change WordProps.noInstallCode removedState.code
            exact hcodeT
          have hclosedV : codeClosed reachable ({ s with locals := e } :
              WordSemStateFiniteExact width C F).code := hclosed
          have hgcV : gcNoNewLocs ({ s with locals := e } :
              WordSemStateFiniteExact width C F).gcFun := hgc
          have hrelV' : wordStateRel reachable { s with locals := e }
              { removedState with locals := e } := by
            simpa only [hcutT] using hrelV
          obtain ⟨s1', hevT, hrel1', hdest1'⟩ :=
            (ihBody { s with locals := e } hcut) res s1 reachable
              { removedState with locals := e }
              ⟨hevC, hresErrC, hrelV', hgcV, hniC, hcodeSV, hcodeTV,
                hdomainC, hclosedV⟩
          simp only [hevT]
          by_cases hcont : wordSemContLoop res = true
          · simp only [ite_eq_left hcont] at hEval ⊢
            have hclockEq : s1'.clock = s1.clock := wordStateRel_clock_eq hrel1'
            by_cases hz : s1.clock = 0
            · have hzT : s1'.clock = 0 := by rw [hclockEq, hz]
              rw [ite_eq_left hz] at hEval
              simp only [Prod.mk.injEq] at hEval
              rcases hEval with ⟨rfl, rfl⟩
              rw [ite_eq_left hzT]
              refine ⟨flushState true s1', rfl, ?_, by simp [destResultLoc]⟩
              exact wordStateRel_flushState_true reachable s1 s1' hrel1'
            · have hzT : s1'.clock ≠ 0 := by
                intro h0
                apply hz
                rw [← hclockEq]
                exact h0
              rw [ite_eq_right hz] at hEval
              have hEvalLoop : evaluate (.loop names c exitNames) (decClock s1) =
                  (result, newState) := by
                simpa only [wordSemSTOP] using hEval
              have hconst := evaluate_consts c { s with locals := e } res s1 hevC
              have hgcS1 : gcNoNewLocs s1.gcFun := by
                rw [← hconst.1]
                exact hgc
              have hcodeEqS := noInstallEvaluateConstCode c { s with locals := e }
                res s1 ⟨hevC, hniC, hcodeSV⟩
              have hcodeS1 : WordProps.noInstallCode s1.code := by
                rw [← hcodeEqS]
                exact hcodeSV
              have hclosed1 : codeClosed reachable s1.code := by
                rw [← hcodeEqS]
                exact hclosedV
              have hcodeEqT := noInstallEvaluateConstCode c
                { removedState with locals := e } res s1'
                ⟨hevT, hniC, hcodeTV⟩
              have hcodeT1 : WordProps.noInstallCode s1'.code := by
                rw [← hcodeEqT]
                exact hcodeTV
              obtain ⟨s2, hevLoopT, hrelOut, hdestOut⟩ :=
                ihCont { s with locals := e } res s1 hcut hevC.symm hcont hz
                  result newState reachable (decClock s1')
                  ⟨hEvalLoop, hresErr,
                    wordStateRel_decClock reachable s1 s1' hrel1',
                    hgcS1, hni, hcodeS1, hcodeT1, hdomain, hclosed1⟩
              rw [ite_eq_right hzT]
              refine ⟨s2, ?_, hrelOut, hdestOut⟩
              simpa only [wordSemSTOP] using hevLoopT
          · simp only [ite_eq_right hcont] at hEval ⊢
            cases res with
            | none =>
                simp only [wordSemContLoop] at hcont
                exact (hcont trivial).elim
            | some r =>
                cases r with
                | «break» k =>
                    cases k with
                    | zero =>
                        cases hexit : WordSemStateFiniteExact.cutState
                            (exitNames, .ln) s1 with
                        | none =>
                            simp only [hexit, Prod.mk.injEq] at hEval
                            exact absurd hEval.1.symm hresErr
                        | some s2 =>
                            simp only [hexit] at hEval
                            obtain ⟨e2, hc2, hs2, hcutT2, hrel2⟩ :=
                              cutState_loop_related hrel1' hexit
                            subst s2
                            simp only [hcutT2]
                            simp only [Prod.mk.injEq] at hEval
                            rcases hEval with ⟨rfl, rfl⟩
                            exact ⟨{ s1' with locals := e2 }, rfl, hrel2,
                              by simp [destResultLoc]⟩
                    | succ k =>
                        exact exitLoop_goal hEval hrel1' hdest1'
                | «continue» n =>
                    cases n with
                    | zero =>
                        simp only [wordSemContLoop] at hcont
                        exact (hcont (by decide)).elim
                    | succ n =>
                        dsimp only at hEval ⊢
                        exact exitLoop_goal hEval hrel1' hdest1'
                | result v vs =>
                    dsimp only at hEval ⊢
                    exact exitLoop_goal hEval hrel1' hdest1'
                | exception v p =>
                    dsimp only at hEval ⊢
                    exact exitLoop_goal hEval hrel1' hdest1'
                | timeOut =>
                    dsimp only at hEval ⊢
                    exact exitLoop_goal hEval hrel1' hdest1'
                | notEnoughSpace =>
                    dsimp only at hEval ⊢
                    exact exitLoop_goal hEval hrel1' hdest1'
                | finalFfi e =>
                    dsimp only at hEval ⊢
                    exact exitLoop_goal hEval hrel1' hdest1'
                | error =>
                    exact (hresErrC rfl).elim

theorem wordRemoval_Seq {width : Nat} [NeZero width] {C : Type} {F : Type}
    (c1 c2 : WordLangProgHOL (BitVec width)) (s : WordSemStateFiniteExact width C F)
    (ih1 : removalPost (width := width) (C := C) (F := F) c1 s)
    (ih2 : ∀ res s1, (res, s1) = evaluate c1 s ∧ res = none →
      removalPost (width := width) (C := C) (F := F) c2 s1) :
    removalPost (width := width) (C := C) (F := F) (.seq c1 c2) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  have ht := (evaluate_def_rebound (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [ht s] at hEval
  cases hev1S : evaluate c1 s with
  | mk res s1 =>
      simp only [hev1S] at hEval
      have hresErr1 : res ≠ some .error := by
        intro h
        rw [h] at hEval
        simp only [Prod.mk.injEq] at hEval
        exact hresErr hEval.1.symm
      have hni1 : noInstallSubprogsHOL c1 = true := by
        have h := hni
        simp only [noInstallSubprogsHOL, notCreatedSubprogsWithMemOp,
          Bool.and_eq_true] at h
        exact h.1
      have hni2 : noInstallSubprogsHOL c2 = true := by
        have h := hni
        simp only [noInstallSubprogsHOL, notCreatedSubprogsWithMemOp,
          Bool.and_eq_true] at h
        exact h.2
      have hdomain1 : sptDomainSet (findWordRef c1) ⊆ sptDomainSet reachable := by
        intro n hn
        apply hdomain
        have hmem : sptMem n (findWordRef c1) := (sptDomainSet_mem _ n).mp hn
        change n ∈ sptDomainSet (findWordRef (.seq c1 c2))
        rw [sptDomainSet_mem]
        change sptMem n (sptUnion (findWordRef c1) (findWordRef c2))
        rw [sptMem_sptUnion]
        exact Or.inl hmem
      have hdomain2 : sptDomainSet (findWordRef c2) ⊆ sptDomainSet reachable := by
        intro n hn
        apply hdomain
        have hmem : sptMem n (findWordRef c2) := (sptDomainSet_mem _ n).mp hn
        change n ∈ sptDomainSet (findWordRef (.seq c1 c2))
        rw [sptDomainSet_mem]
        change sptMem n (sptUnion (findWordRef c1) (findWordRef c2))
        rw [sptMem_sptUnion]
        exact Or.inr hmem
      obtain ⟨s1', hev1T, hrel1, hdest1⟩ :=
        ih1 res s1 reachable removedState
          ⟨hev1S, hresErr1, hrel, hgc, hni1, hcodeS, hcodeT, hdomain1, hclosed⟩
      by_cases hresNone : res = none
      · simp only [hresNone] at hEval
        have hEval2 : evaluate c2 s1 = (result, newState) := hEval
        have hconst := evaluate_consts c1 s res s1 hev1S
        have hgc2 : gcNoNewLocs s1.gcFun := by
          rw [← hconst.1]
          exact hgc
        have hcodeEqS := noInstallEvaluateConstCode c1 s res s1
          ⟨hev1S, hni1, hcodeS⟩
        have hcodeEqT := noInstallEvaluateConstCode c1 removedState res s1'
          ⟨hev1T, hni1, hcodeT⟩
        have hcodeS2 : WordProps.noInstallCode s1.code := by
          rw [← hcodeEqS]
          exact hcodeS
        have hcodeT2 : WordProps.noInstallCode s1'.code := by
          rw [← hcodeEqT]
          exact hcodeT
        have hclosed2 : codeClosed reachable s1.code := by
          rw [← hcodeEqS]
          exact hclosed
        obtain ⟨s2, hev2T, hrel2, hdest2⟩ :=
          ih2 res s1 ⟨hev1S.symm, hresNone⟩ result newState reachable s1'
            ⟨hEval2, hresErr, hrel1, hgc2, hni2, hcodeS2, hcodeT2, hdomain2, hclosed2⟩
        have hEvalT : evaluate (.seq c1 c2) removedState = (result, s2) := by
          rw [ht removedState]
          simp only [hev1T]
          rw [show res = none from hresNone]
          exact hev2T
        exact ⟨s2, hEvalT, hrel2, hdest2⟩
      · cases res with
        | none => exact absurd rfl hresNone
        | some r =>
            simp only [Prod.mk.injEq] at hEval
            rcases hEval with ⟨rfl, rfl⟩
            have hEvalT : evaluate (.seq c1 c2) removedState = (some r, s1') := by
              rw [ht removedState]
              simp only [hev1T]
            exact ⟨s1', hEvalT, hrel1, hdest1⟩

end Flapjack.Compiler.Backend.WordElim
