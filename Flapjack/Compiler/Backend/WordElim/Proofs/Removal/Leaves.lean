module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Common

@[expose] public section

/-!
# Straight-line cases of `word_removal_lemma`

One lemma per HOL `Resume word_removal_lemma` case for the non-recursive
program forms, each stated as an instance of `removalPost`.
-/

namespace Flapjack.Compiler.Backend.WordElim

open WordSemStateFiniteExact

theorem wordRemoval_Skip {width : Nat} [NeZero width] {C : Type} {F : Type}
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) .skip s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  simp only [Prod.mk.injEq] at hEval
  rcases hEval with ⟨rfl, rfl⟩
  exact ⟨removedState, rfl, hrel, by simp [destResultLoc]⟩

theorem wordRemoval_Break {width : Nat} [NeZero width] {C : Type} {F : Type}
    (k : Nat) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.break k) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  simp only [Prod.mk.injEq] at hEval
  rcases hEval with ⟨rfl, rfl⟩
  exact ⟨removedState, rfl, hrel, by simp [destResultLoc]⟩

theorem wordRemoval_Continue {width : Nat} [NeZero width] {C : Type} {F : Type}
    (k : Nat) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.continue k) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  simp only [Prod.mk.injEq] at hEval
  rcases hEval with ⟨rfl, rfl⟩
  exact ⟨removedState, rfl, hrel, by simp [destResultLoc]⟩

theorem wordRemoval_Install {width : Nat} [NeZero width] {C : Type} {F : Type}
    (ptr len dptr dlen : Nat) (names : WordLangCutsetsHOL)
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.install ptr len dptr dlen names) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  simp only [noInstallSubprogsHOL, notCreatedSubprogsWithMemOp] at hni
  exact absurd hni (by decide)

theorem wordRemoval_Tick {width : Nat} [NeZero width] {C : Type} {F : Type}
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) .tick s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  by_cases hz : s.clock = 0
  · have hclock := wordStateRel_clock_eq hrel
    have hzT : removedState.clock = 0 := by
      rw [hclock]
      exact hz
    have hEvalT : evaluate .tick removedState = (some .timeOut, flushState true removedState) := by
      rw [WordSemStateFiniteExact.evaluate]
      simp [hzT]
    have hEvalS : evaluate .tick s = (some .timeOut, flushState true s) := by
      rw [WordSemStateFiniteExact.evaluate]
      simp [hz]
    rw [hEvalS] at hEval
    simp only [Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩
    refine ⟨flushState true removedState, hEvalT, ?_, ?_⟩
    · exact wordStateRel_flushState_true reachable s removedState hrel
    · simp [destResultLoc]
  · have hclock := wordStateRel_clock_eq hrel
    have hzT : ¬ removedState.clock = 0 := by
      rw [hclock]
      exact hz
    have hEvalT : evaluate .tick removedState = (none, decClock removedState) := by
      rw [WordSemStateFiniteExact.evaluate]
      simp [hzT]
    have hEvalS : evaluate .tick s = (none, decClock s) := by
      rw [WordSemStateFiniteExact.evaluate]
      simp [hz]
    rw [hEvalS] at hEval
    simp only [Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩
    have hrelDec : wordStateRel reachable (decClock s) (decClock removedState) := by
      have h := wordStateRel_setClock reachable s removedState (s.clock - 1) hrel
      simpa only [decClock, hclock] using h
    refine ⟨decClock removedState, hEvalT, hrelDec, ?_⟩
    simp [destResultLoc]

theorem wordRemoval_Get {width : Nat} [NeZero width] {C : Type} {F : Type}
    (v : Nat) (name : WordStoreHOL) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.get v name) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  cases hstore : WordSemStateFiniteExact.getStore name s with
  | none =>
      simp only [hstore, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some x =>
      simp only [hstore, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have hstoreT : WordSemStateFiniteExact.getStore name removedState = some x := by
        rw [wordStateRel_getStore reachable s removedState name hrel]
        exact hstore
      have hsub := destWordLoc_getStore_subset_reachable reachable s removedState hrel hstore
      refine ⟨setVar v x removedState, ?_, ?_, ?_⟩
      · rfl
      · exact wordStateRel_setVar reachable s removedState x v ⟨hrel, hsub⟩
      · simp [destResultLoc]

theorem wordRemoval_Assign {width : Nat} [NeZero width] {C : Type} {F : Type}
    (v : Nat) (exp : WordLangExpHOL (BitVec width))
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.assign v exp) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  cases hw : wordExp s exp with
  | none =>
      simp only [hw, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some w =>
      simp only [hw, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have hwT : wordExp removedState exp = some w := by
        rw [wordStateRel_wordExp s exp removedState reachable hrel]
        exact hw
      have hsub := destWordLoc_wordExp_subset_reachable reachable s removedState exp hrel hw
      refine ⟨setVar v w removedState, ?_, ?_, ?_⟩
      · rfl
      · exact wordStateRel_setVar reachable s removedState w v ⟨hrel, hsub⟩
      · simp [destResultLoc]

theorem wordRemoval_OpCurrHeap {width : Nat} [NeZero width] {C : Type} {F : Type}
    (b : BinOp) (dst src : Nat) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.opCurrHeap b dst src) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  let exp : WordLangExpHOL (BitVec width) := .op b [.var src, .lookup .currHeap]
  cases hw : wordExp s exp with
  | none =>
      simp only [exp, hw, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some w =>
      simp only [exp, hw, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have hwT : wordExp removedState exp = some w := by
        rw [wordStateRel_wordExp s exp removedState reachable hrel]
        exact hw
      have hsub := destWordLoc_wordExp_subset_reachable reachable s removedState exp hrel hw
      refine ⟨setVar dst w removedState, ?_, ?_, ?_⟩
      · rfl
      · exact wordStateRel_setVar reachable s removedState w dst ⟨hrel, hsub⟩
      · simp [destResultLoc]

theorem wordRemoval_Set {width : Nat} [NeZero width] {C : Type} {F : Type}
    (v : WordStoreHOL) (exp : WordLangExpHOL (BitVec width))
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.set v exp) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  by_cases hvl : v = .handler ∨ v = .bitmapBase
  · simp only [hvl, ↓reduceIte, Prod.mk.injEq] at hEval
    exact absurd hEval.1.symm hresErr
  · simp only [hvl, ↓reduceIte] at hEval
    simp only [hvl, ↓reduceIte]
    cases hw : wordExp s exp with
    | none =>
        simp only [hw, Prod.mk.injEq] at hEval
        exact absurd hEval.1.symm hresErr
    | some w =>
        simp only [hw, Prod.mk.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        have hwT : wordExp removedState exp = some w := by
          rw [wordStateRel_wordExp s exp removedState reachable hrel]
          exact hw
        have hsub := destWordLoc_wordExp_subset_reachable reachable s removedState exp hrel hw
        refine ⟨setStore v w removedState, ?_, ?_, ?_⟩
        · rfl
        · exact wordStateRel_setStore reachable s removedState v w hrel hsub
        · simp [destResultLoc]

theorem wordRemoval_Store {width : Nat} [NeZero width] {C : Type} {F : Type}
    (exp : WordLangExpHOL (BitVec width)) (v : Nat)
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.store exp v) s := by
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
      | word addr =>
          cases hv : getVar v s with
          | none =>
              simp only [hw, hv, Prod.mk.injEq] at hEval
              exact absurd hEval.1.symm hresErr
          | some value =>
              cases hms : memStore addr value s with
              | none =>
                  simp only [hw, hv, hms, Prod.mk.injEq] at hEval
                  exact absurd hEval.1.symm hresErr
              | some s1 =>
                  simp only [hw, hv, hms, Prod.mk.injEq] at hEval
                  rcases hEval with ⟨rfl, rfl⟩
                  have hwT : wordExp removedState exp = some (.word addr) := by
                    rw [wordStateRel_wordExp s exp removedState reachable hrel]
                    exact hw
                  have hvT : getVar v removedState = some value := by
                    rw [wordStateRel_getVar reachable s removedState v hrel]
                    exact hv
                  have hsub := destWordLoc_getVar_subset_reachable reachable s removedState
                    hrel hv
                  obtain ⟨t1, hmt, hrel'⟩ :=
                    wordStateRel_memStore_SOME reachable s removedState addr value hrel
                      hsub hms
                  refine ⟨t1, ?_, hrel', ?_⟩
                  · simp only [hmt]
                  · simp [destResultLoc]

theorem wordRemoval_LocValue {width : Nat} [NeZero width] {C : Type} {F : Type}
    (r l1 : Nat) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.locValue r l1) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  by_cases hmem : sptMem l1 s.code
  · have hmemFind : l1 ∈ sptDomainSet
        (findWordRef ((.locValue r l1 : WordLangProgHOL (BitVec width)))) := by
      rw [sptDomainSet_mem, findWordRef]
      simp [sptMem_sptInsert]
    have hsub : sptMem l1 reachable :=
      (sptDomainSet_mem reachable l1).mp (hdomain hmemFind)
    have hcodeRel := wordStateRel_codeRel hrel
    have hlook := hcodeRel l1 hsub
    have hmemT : sptMem l1 removedState.code := by
      obtain ⟨value, hvalue⟩ := (sptMem_iff_lookup l1 s.code).mp hmem
      exact (sptMem_iff_lookup l1 removedState.code).mpr
        ⟨value, by simpa [hlook] using hvalue⟩
    simp only [hmem] at hEval
    rcases hEval with ⟨rfl, rfl⟩
    have hsubLoc : (match destWordLoc (.loc l1 0 : WordLocW width) with
        | none => (∅ : Set Nat)
        | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable := by
      intro x hx
      simp only [destWordLoc_loc, Set.mem_singleton_iff] at hx
      subst x
      exact (sptDomainSet_mem reachable l1).mpr hsub
    refine ⟨setVar r (.loc l1 0) removedState, ?_, ?_, ?_⟩
    · rw [ite_eq_left hmemT]
    · exact wordStateRel_setVar reachable s removedState (.loc l1 0) r ⟨hrel, hsubLoc⟩
    · simp [destResultLoc]
  · simp only [hmem, ↓reduceIte, Prod.mk.injEq] at hEval
    exact absurd hEval.1.symm hresErr

theorem wordRemoval_Alloc {width : Nat} [NeZero width] {C : Type} {F : Type}
    (n : Nat) (names : WordLangCutsetsHOL) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.alloc n names) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  cases hv : getVar n s with
  | none =>
      simp only [hv, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some value =>
      cases value with
      | loc block offset =>
          simp only [hv, Prod.mk.injEq] at hEval
          exact absurd hEval.1.symm hresErr
      | word w =>
          simp only [hv] at hEval
          have hvT : getVar n removedState = some (.word w) := by
            rw [wordStateRel_getVar reachable s removedState n hrel]
            exact hv
          have hgc' : gcNoNewLocs s.gcFun := hgc
          obtain ⟨t1, hallocT, hrel', hdest⟩ := wordStateRel_alloc reachable s removedState
            result w names newState ⟨hrel, hresErr, hgc'⟩ hEval
          refine ⟨t1, ?_, hrel', hdest⟩
          simpa only [hv] using hallocT

theorem wordRemoval_Inst {width : Nat} [NeZero width] {C : Type} {F : Type}
    (i : WordLangInst (BitVec width)) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.inst i) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  cases hs : inst i s with
  | none =>
      simp only [hs, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some s1 =>
      simp only [hs, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, rfl⟩
      have hnone := wordStateRel_inst_NONE reachable s removedState i hrel
      cases ht : inst i removedState with
      | none =>
          rw [ht, hs] at hnone
          simp at hnone
      | some t1 =>
          have hrel' := wordStateRel_inst_SOME reachable s removedState i s1 t1 hrel ⟨hs, ht⟩
          refine ⟨t1, ?_, hrel', ?_⟩
          · rfl
          · simp [destResultLoc]

theorem wordRemoval_Move {width : Nat} [NeZero width] {C : Type} {F : Type}
    (pri : Nat) (moves : List (Nat × Nat))
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.move pri moves) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  by_cases hnodup : (moves.map Prod.fst).Nodup
  · simp only [hnodup, ↓reduceIte] at hEval ⊢
    cases hv : WordSemStateFiniteExact.getVars (moves.map Prod.snd) s with
    | none =>
        simp only [hv, Prod.mk.injEq] at hEval
        exact absurd hEval.1.symm hresErr
    | some vs =>
        simp only [hv, Prod.mk.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        have hsubset : {location | ∃ value ∈ vs,
            location ∈ (match destWordLoc value with
              | none => (∅ : Set Nat)
              | some n => ({n} : Set Nat))} ⊆ sptDomainSet reachable := by
          rintro loc ⟨value, hvalue, hlocmem⟩
          cases value with
          | word w => simp at hlocmem
          | loc block offset =>
              simp only [destWordLoc_loc, Set.mem_singleton_iff] at hlocmem
              subst loc
              obtain ⟨key, hkey⟩ := getVars_locals (moves.map Prod.snd) s vs
                (.loc block offset) ⟨hv, hvalue⟩
              have hmem : sptMem block (getLocals s.locals) :=
                (domainGetLocalsLookup block s.locals).mpr ⟨key, offset, hkey⟩
              exact (sptDomainSet_mem reachable block).mpr
                (wordStateRel_domain hrel block (by
                  show block ∈ sptDomainSet (findLocState s)
                  rw [domain_findLocState s]
                  exact Or.inl (Or.inl (Or.inl hmem))))
        have hlen : (moves.map Prod.fst).length = vs.length := by
          have := getVarsLengthLemma (moves.map Prod.snd) s vs hv
          rw [this]
          simp
        refine ⟨setVars (moves.map Prod.fst) vs removedState, rfl, ?_, ?_⟩
        · exact wordStateRel_setVars reachable s removedState vs
            (moves.map Prod.fst) ⟨hrel, hsubset, hlen⟩
        · simp [destResultLoc]
  · simp only [hnodup, ↓reduceIte, Prod.mk.injEq] at hEval
    exact absurd hEval.1.symm hresErr

theorem wordRemoval_Return {width : Nat} [NeZero width] {C : Type} {F : Type}
    (n : Nat) (ms : List Nat) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.return n ms) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  cases hv : getVar n s with
  | none =>
      simp only [hv, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some value =>
      cases value with
      | word w =>
          simp only [hv, Prod.mk.injEq] at hEval
          exact absurd hEval.1.symm hresErr
      | loc l1 l2 =>
          cases hvs : WordSemStateFiniteExact.getVars ms s with
          | none =>
              simp only [hv, hvs, Prod.mk.injEq] at hEval
              exact absurd hEval.1.symm hresErr
          | some ys =>
              simp only [hv, hvs, Prod.mk.injEq] at hEval
              rcases hEval with ⟨rfl, rfl⟩
              have hsubRes : (destResultLoc
                  (some (.result (.loc l1 l2) ys)) : Set Nat) ⊆
                  sptDomainSet reachable := by
                intro loc hmem
                simp only [destResultLoc] at hmem
                obtain ⟨value, hvalue, hdest⟩ := hmem
                cases value with
                | word w => simp [destWordLoc] at hdest
                | loc block offset =>
                    have hlocEq :
                        destWordLoc (.loc block offset : WordLocW width) = some block :=
                      rfl
                    rw [hlocEq] at hdest
                    obtain rfl := Option.some.inj hdest
                    obtain ⟨key, hkey⟩ := getVars_locals ms s ys
                      (.loc block offset) ⟨hvs, hvalue⟩
                    have hlocmem : sptMem block (getLocals s.locals) :=
                      (domainGetLocalsLookup block s.locals).mpr ⟨key, offset, hkey⟩
                    exact (sptDomainSet_mem reachable block).mpr
                      (wordStateRel_domain hrel block (by
                        show block ∈ sptDomainSet (findLocState s)
                        rw [domain_findLocState s]
                        exact Or.inl (Or.inl (Or.inl hlocmem))))
              refine ⟨flushState false removedState, rfl, ?_, hsubRes⟩
              exact wordStateRel_flushState_false reachable s removedState hrel

theorem wordRemoval_Raise {width : Nat} [NeZero width] {C : Type} {F : Type}
    (n : Nat) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.raise n) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  cases hv : getVar n s with
  | none =>
      simp only [hv, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some w =>
      cases hj : jumpExc s with
      | none =>
          simp only [hv, hj, Prod.mk.injEq] at hEval
          exact absurd hEval.1.symm hresErr
      | some triple =>
          rcases triple with ⟨s', l1, l2⟩
          simp only [hv, hj, Prod.mk.injEq] at hEval
          rcases hEval with ⟨rfl, rfl⟩
          obtain ⟨t1, hjT, hrel'⟩ := wordStateRel_jumpExc reachable s removedState
            s' l1 l2 hrel hj
          have hsubRes : (destResultLoc
              (some (.exception (.loc l1 l2) w)) : Set Nat) ⊆
              sptDomainSet reachable := by
            cases w with
            | word w => simp [destResultLoc]
            | loc block offset =>
                have hsub := destWordLoc_getVar_subset_reachable reachable s removedState
                  hrel hv
                intro loc hmem
                simp only [destResultLoc] at hmem
                subst loc
                let hx : block ∈ (match destWordLoc (.loc block offset : WordLocW width) with
                    | none => (∅ : Set Nat)
                    | some location => ({location} : Set Nat)) := by simp
                exact hsub hx
          refine ⟨t1, ?_, hrel', hsubRes⟩
          simp only [hjT]

theorem wordRemoval_CodeBufferWrite {width : Nat} [NeZero width] {C : Type} {F : Type}
    (r1 r2 : Nat) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.codeBufferWrite r1 r2) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  cases h1 : getVar r1 s with
  | none =>
      simp only [h1, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some v1 =>
      cases v1 with
      | loc block offset =>
          simp only [h1, Prod.mk.injEq] at hEval
          exact absurd hEval.1.symm hresErr
      | word w1 =>
          cases h2 : getVar r2 s with
          | none =>
              simp only [h1, h2, Prod.mk.injEq] at hEval
              exact absurd hEval.1.symm hresErr
          | some v2 =>
              cases v2 with
              | loc block offset =>
                  simp only [h1, h2, Prod.mk.injEq] at hEval
                  exact absurd hEval.1.symm hresErr
              | word w2 =>
                  cases hb : wordSemBufferWrite s.codeBuffer w1 (w2.setWidth 8) with
                  | none =>
                      simp only [h1, h2, hb, Prod.mk.injEq] at hEval
                      exact absurd hEval.1.symm hresErr
                  | some newCb =>
                      simp only [h1, h2, hb, Prod.mk.injEq] at hEval
                      rcases hEval with ⟨rfl, rfl⟩
                      have h1T : getVar r1 removedState = some (.word w1) := by
                        rw [wordStateRel_getVar reachable s removedState r1 hrel]
                        exact h1
                      have h2T : getVar r2 removedState = some (.word w2) := by
                        rw [wordStateRel_getVar reachable s removedState r2 hrel]
                        exact h2
                      have hcbT : removedState.codeBuffer = s.codeBuffer :=
                        (stateRelReads hrel).codeBuffer
                      have hbT : wordSemBufferWrite removedState.codeBuffer w1
                          (w2.setWidth 8) = some newCb := by
                        rw [hcbT]
                        exact hb
                      refine ⟨{ s with codeBuffer := newCb, code := removedState.code },
                        ?_, ?_, ?_⟩
                      · simp only [hb]
                      · exact wordStateRel_codeBuffer_source reachable s removedState newCb hrel
                      · simp [destResultLoc]

theorem wordRemoval_DataBufferWrite {width : Nat} [NeZero width] {C : Type} {F : Type}
    (r1 r2 : Nat) (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F) (.dataBufferWrite r1 r2) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  removalStep hEval hrel
  cases h1 : getVar r1 s with
  | none =>
      simp only [h1, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some v1 =>
      cases v1 with
      | loc block offset =>
          simp only [h1, Prod.mk.injEq] at hEval
          exact absurd hEval.1.symm hresErr
      | word w1 =>
          cases h2 : getVar r2 s with
          | none =>
              simp only [h1, h2, Prod.mk.injEq] at hEval
              exact absurd hEval.1.symm hresErr
          | some v2 =>
              cases v2 with
              | loc block offset =>
                  simp only [h1, h2, Prod.mk.injEq] at hEval
                  exact absurd hEval.1.symm hresErr
              | word w2 =>
                  cases hb : wordSemBufferWrite s.dataBuffer w1 w2 with
                  | none =>
                      simp only [h1, h2, hb, Prod.mk.injEq] at hEval
                      exact absurd hEval.1.symm hresErr
                  | some newDb =>
                      simp only [h1, h2, hb, Prod.mk.injEq] at hEval
                      rcases hEval with ⟨rfl, rfl⟩
                      have h1T : getVar r1 removedState = some (.word w1) := by
                        rw [wordStateRel_getVar reachable s removedState r1 hrel]
                        exact h1
                      have h2T : getVar r2 removedState = some (.word w2) := by
                        rw [wordStateRel_getVar reachable s removedState r2 hrel]
                        exact h2
                      have hdbT : removedState.dataBuffer = s.dataBuffer :=
                        (stateRelReads hrel).dataBuffer
                      have hbT : wordSemBufferWrite removedState.dataBuffer w1 w2 =
                          some newDb := by
                        rw [hdbT]
                        exact hb
                      refine ⟨{ s with dataBuffer := newDb, code := removedState.code },
                        ?_, ?_, ?_⟩
                      · simp only [hb]
                      · exact wordStateRel_dataBuffer_source reachable s removedState newDb hrel
                      · simp [destResultLoc]

end Flapjack.Compiler.Backend.WordElim
