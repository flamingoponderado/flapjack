module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Common
public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Leaves
public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.StoreConsts
public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.ShareInst
public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Ffi
public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Control
public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Call
public import Flapjack.Compiler.Backend.FlatElim.Proofs.Reachability

@[expose] public section

/-!
# Assembled `word_removal_lemma`

The tagged port of HOL `word_removal_lemma`, obtained from the rebound
`evaluate_ind` and one untagged case lemma per HOL `Resume` case, followed by
the refactored `word_removal_thm`.  Length notes are recorded beside the
declarations and in the manifest rows.
-/

namespace Flapjack.Compiler.Backend.WordElim

open WordSemStateFiniteExact
open Flapjack.Compiler.Backend.FlatElim

namespace WordElimLemmaSupport

/-- Same-module canonical finite-support witness for the `fpRegs`/`store`
    fields named by the tagged statements of this module. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] {C : Type} {F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end WordElimLemmaSupport

/-- Exact HOL `word_removal_lemma` (`word_elimProofScript.sml:931-1601`):
    for every program and state, the premise conjunction gives a removed-state
    run with the same result, a related final state and result locations inside
    `reachable`.  The state carrier is the tagged `WordSemStateFiniteExact`
    whose `fpRegs`/`store` fields are the canonical `HolFiniteMapExact` maps
    (same-module witness in `WordElimLemmaSupport`); words use positive
    `BitVec`s and `set_as_list_canonical` records the canonical enumeration
    order of the set-to-list users the statement depends on.  Length: HOL is
    671 lines from the Theorem line through QED including all `Resume` cases
    (931-1601); the Lean proof is the assembled `evaluate_ind` over the
    `Removal/` files, 4323 lines total including untagged case lemmas and
    helpers (about 6.4x), disclosed over 2x. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_removal_lemma"
  (fmap_as_finite_support := [fpRegs, store]) (set_as_list_canonical)
  (words_as_type_indexed_bitvec)]
theorem wordRemovalLemma {width : Nat} [NeZero width] {C : Type} {F : Type}
    (program : WordLangProgHOL (BitVec width))
    (state : WordSemStateFiniteExact width C F)
    (result : Option (WordSemResult width))
    (new_state : WordSemStateFiniteExact width C F)
    (reachable : NumSet)
    (removed_state : WordSemStateFiniteExact width C F)
    (h : evaluate program state = (result, new_state) ∧
      result ≠ some .error ∧ wordStateRel reachable state removed_state ∧
      gcNoNewLocs state.gcFun ∧ noInstallSubprogsHOL program = true ∧
      WordProps.noInstallCode state.code ∧
      WordProps.noInstallCode removed_state.code ∧
      sptDomainSet (findWordRef program) ⊆ sptDomainSet reachable ∧
      codeClosed reachable state.code) :
    ∃ s, evaluate program removed_state = (result, s) ∧
      wordStateRel reachable new_state s ∧
      (destResultLoc result : Set Nat) ⊆ sptDomainSet reachable := by
  have hmain : ∀ (p : WordLangProgHOL (BitVec width))
      (st : WordSemStateFiniteExact width C F), removalPost p st := by
    apply evaluate_ind (P := fun p st => removalPost (width := width) (C := C) (F := F) p st)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro st
      exact wordRemoval_Skip st
    · intro n names st
      exact wordRemoval_Alloc n names st
    · intro t1 t2 addr offset words st
      exact wordRemoval_StoreConsts t1 t2 addr offset words st
    · intro pri moves st
      exact wordRemoval_Move pri moves st
    · intro i st
      exact wordRemoval_Inst i st
    · intro v exp st
      exact wordRemoval_Assign v exp st
    · intro v name st
      exact wordRemoval_Get v name st
    · intro v exp st
      exact wordRemoval_Set v exp st
    · intro b dst src st
      exact wordRemoval_OpCurrHeap b dst src st
    · intro exp v st
      exact wordRemoval_Store exp v st
    · intro st
      exact wordRemoval_Tick st
    · intro p st ih
      exact wordRemoval_MustTerminate p st ih
    · intro c1 c2 st ih
      exact wordRemoval_Seq c1 c2 st ih.2 ih.1
    · intro n ms st
      exact wordRemoval_Return n ms st
    · intro n st
      exact wordRemoval_Raise n st
    · intro k st
      exact wordRemoval_Break k st
    · intro k st
      exact wordRemoval_Continue k st
    · intro cmp r1 ri c1 c2 st ih
      exact wordRemoval_If cmp r1 ri c1 c2 st ih.1 ih.2
    · intro names c exitNames st ih
      refine wordRemoval_Loop names c exitNames st ?_ ih.2
      intro v res s1 hcut hev hcont hz
      simpa only [wordSemSTOP] using ih.1 v res s1 ⟨hcut, hev, hcont, hz⟩
    · intro r l1 st
      exact wordRemoval_LocValue r l1 st
    · intro ptr len dptr dlen names st
      exact wordRemoval_Install ptr len dptr dlen names st
    · intro r1 r2 st
      exact wordRemoval_CodeBufferWrite r1 r2 st
    · intro r1 r2 st
      exact wordRemoval_DataBufferWrite r1 r2 st
    · intro ffiIndex ptr1 len1 ptr2 len2 names st
      exact wordRemoval_FFI ffiIndex ptr1 len1 ptr2 len2 names st
    · intro op v exp st
      exact wordRemoval_ShareInst op v exp st
    · intro ret dest args handler st ih
      rcases ih with ⟨ihRet, ihExc, ihCallee, ihTail⟩
      refine wordRemoval_Call ret dest args handler st ?_ ?_ ?_ ?_
      · intro xs args1 prog ss2 n names retHandler l1 l2 envs s2 x ys s1
          hg hbad hf hret hnames he hz hev hguard hp hdomEq
        exact ihRet xs (args1, prog, ss2) args1 (prog, ss2) prog ss2
          (n, names, retHandler, l1, l2) n (names, retHandler, l1, l2) names
          (retHandler, l1, l2) retHandler (l1, l2) l1 l2 envs
          (some (.result x ys)) s2 (.result x ys) x ys s1
          ⟨hg, hbad, hf, rfl, rfl, hret, rfl, rfl, rfl, rfl, hnames, he, hz,
            hev, rfl, rfl, hguard, hp, hdomEq⟩
      · intro xs args1 prog ss2 n names retHandler l1 l2 envs s2 x' y n'
          hprog l1' l2' hg hbad hf hret hnames he hz hev hh hloc hdomEq
        exact ihExc xs (args1, prog, ss2) args1 (prog, ss2) prog ss2
          (n, names, retHandler, l1, l2) n (names, retHandler, l1, l2) names
          (retHandler, l1, l2) retHandler (l1, l2) l1 l2 envs
          (some (.exception x' y)) s2 (.exception x' y) x' y
          (n', hprog, l1', l2') n' (hprog, l1', l2') hprog (l1', l2') l1' l2'
          ⟨hg, hbad, hf, rfl, rfl, hret, rfl, rfl, rfl, rfl, hnames, he, hz,
            hev, rfl, rfl, hh, rfl, rfl, rfl, hloc, hdomEq⟩
      · intro xs args1 prog ss2 n names retHandler l1 l2 envs
          hg hbad hf hret hnames he hz
        exact ihCallee xs (args1, prog, ss2) args1 (prog, ss2) prog ss2
          (n, names, retHandler, l1, l2) n (names, retHandler, l1, l2) names
          (retHandler, l1, l2) retHandler (l1, l2) l1 l2 envs
          ⟨hg, hbad, hf, rfl, rfl, hret, rfl, rfl, rfl, rfl, hnames, he, hz⟩
      · intro xs args1 prog ss2 hg hbad hf hret hhandler hz
        exact ihTail xs (args1, prog, ss2) args1 (prog, ss2) prog ss2
          ⟨hg, hbad, hf, rfl, rfl, hret, hhandler, hz⟩
  exact hmain program state result new_state reachable removed_state h

private theorem lookup_removeWordCode_of_reachable {α β : Type}
    (reachable : Spt β) (entries : List (Nat × α)) (n : Nat)
    (hn : sptMem n reachable) :
    List.lookup n (removeWordCode reachable entries) = List.lookup n entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨k, v⟩ := entry
      have hkeep : (sptLookup k reachable).isSome = true ↔ sptMem k reachable := by
        constructor
        · intro h
          exact (sptMem_iff_lookup k reachable).mpr (Option.isSome_iff_exists.mp h)
        · intro h
          exact Option.isSome_iff_exists.mpr
            ((sptMem_iff_lookup k reachable).mp h)
      by_cases hkn : k = n
      · subst hkn
        have hk : (sptLookup k reachable).isSome = true := hkeep.mpr hn
        have hbeq : (k == k) = true := beq_self_eq_true k
        simp only [removeWordCode, List.filter_cons, List.lookup_cons, hk,
          ite_true, hbeq]
      · have hbeq : (n == k) = false :=
          beq_eq_false_iff_ne.mpr (fun h => hkn h.symm)
        by_cases hk : (sptLookup k reachable).isSome = true
        · simp only [removeWordCode, List.filter_cons, List.lookup_cons, hk,
            ite_true, hbeq]
          simpa only [removeWordCode] using ih
        · have hkf : (sptLookup k reachable).isSome = false :=
            Bool.eq_false_iff.mpr hk
          simp only [removeWordCode, List.filter_cons, List.lookup_cons, hkf,
            Bool.false_eq_true, ite_false, hbeq]
          simpa only [removeWordCode] using ih

private theorem lookup_removeWordCode_eq_none_of_not_mem {α β : Type}
    (reachable : Spt β) (entries : List (Nat × α)) (key : Nat)
    (hkey : ¬ sptMem key reachable) :
    List.lookup key (removeWordCode reachable entries) = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  rw [removeWordCode] at hp
  rcases List.mem_filter.mp hp with ⟨_, hpred⟩
  have hreach : sptMem p.1 reachable :=
    (sptMem_iff_lookup p.1 reachable).mpr (Option.isSome_iff_exists.mp hpred)
  have hne : key ≠ p.1 := fun h => hkey (h ▸ hreach)
  simp [bne, hne]

/-- HOL `word_removal_thm` (`word_elimProofScript.sml:1605-1663`): the
    top-level call on the closed-over code evaluates identically after removing
    unreachable code according to the closure.  The HOL theorem has one unused
    quantified variable `r : δ` (independent type variable), omitted per the
    unused-binder rule and noted in the manifest row.  The state carrier is the
    tagged `WordSemStateFiniteExact` with canonical `HolFiniteMapExact`
    `fpRegs`/`store` fields (same-module witness in `WordElimLemmaSupport`);
    words use positive `BitVec`s.  Length: HOL is 59 lines from the Theorem
    line through QED (1605-1663); Lean is 159 lines including the two lookup
    helper lemmas and docstring (about 2.7x), disclosed over 2x. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_removal_thm"
  (fmap_as_finite_support := [fpRegs, store]) (set_as_list_canonical)
  (words_as_type_indexed_bitvec)]
theorem wordRemovalThm {width : Nat} [NeZero width] {C : Type} {F : Type}
    (start : Nat) (state : WordSemStateFiniteExact width C F)
    (result : Option (WordSemResult width))
    (new_state : WordSemStateFiniteExact width C F)
    (reachable : NumSet)
    (code1 : List (Nat × Nat × WordLangProgHOL (BitVec width)))
    (h : evaluate (.call none (some start) [0] none) state = (result, new_state) ∧
      result ≠ some .error ∧
      state.code = sptFromAList code1 ∧
      sptDomainSet (findLocState state) ⊆ sptDomainSet reachable ∧
      gcNoNewLocs state.gcFun ∧
      reachable = closureTotal (sptInsert start () .ln) (analyseWordCode code1) ∧
      (code1.map Prod.fst).Nodup ∧
      WordProps.noInstallCode state.code) :
    ∃ s, evaluate (.call none (some start) [0] none)
      { state with code := sptFromAList (removeWordCode reachable code1) } =
        (result, s) := by
  rcases h with ⟨hEval, hresErr, hcodeEq, hdomSub, hgc, hreachEq, hnodup, hniCode⟩
  let removedState : WordSemStateFiniteExact width C F :=
    { state with code := sptFromAList (removeWordCode reachable code1) }
  have hlookEq : ∀ n, sptMem n reachable →
      sptLookup n removedState.code = sptLookup n state.code := by
    intro n hn
    dsimp only [removedState]
    rw [hcodeEq, sptLookup_sptFromAList, sptLookup_sptFromAList,
      sptAListLookup_eq_lookup, sptAListLookup_eq_lookup]
    exact lookup_removeWordCode_of_reachable reachable code1 n hn
  have hrel : wordStateRel reachable state removedState := by
    rw [wordStateRel]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro n hn
      exact hlookEq n hn
    · intro n hn
      exact (sptDomainSet_mem reachable n).mp
        (hdomSub ((sptDomainSet_mem (findLocState state) n).mpr hn))
  let callProg : WordLangProgHOL (BitVec width) :=
    .call none (some start) [0] none
  have hniProg : noInstallSubprogsHOL callProg = true := by
    dsimp only [callProg]
    unfold noInstallSubprogsHOL notCreatedSubprogsWithMemOp
    dsimp only
    rfl
  have hstart : sptMem start reachable := by
    rw [hreachEq]
    change sptDomain (closureTotal (sptInsert start () .ln)
      (analyseWordCode code1)) start
    rw [closureTotal_reachable]
    refine ⟨start, ?_, ?_⟩
    · change sptMem start (sptInsert start () .ln)
      rw [sptMem_sptInsert]
      left
      rfl
    · exact Relation.ReflTransGen.refl
  have hdomainProg : sptDomainSet (findWordRef callProg) ⊆ sptDomainSet reachable := by
    intro n hn
    rw [sptDomainSet_mem] at hn ⊢
    have hfind : findWordRef callProg = sptInsert start () .ln := by
      dsimp only [callProg]
      simp [findWordRef]
    rw [hfind, sptMem_sptInsert] at hn
    rcases hn with rfl | hnone
    · exact (sptDomainSet_mem reachable n).mpr hstart
    · simp only [sptMem_ln] at hnone
  have hcodeClosed : codeClosed reachable state.code := by
    refine ⟨code1, hcodeEq, ?_⟩
    intro n m ⟨hn, hpathNM⟩
    rw [hreachEq] at hn ⊢
    change sptDomain (closureTotal (sptInsert start () .ln)
      (analyseWordCode code1)) n at hn
    rw [closureTotal_reachable] at hn
    change sptDomain (closureTotal (sptInsert start () .ln)
      (analyseWordCode code1)) m
    rw [closureTotal_reachable]
    rcases hn with ⟨root, hroot, hpath⟩
    exact ⟨root, hroot, hpath.trans hpathNM⟩
  have hcodeRemoved : WordProps.noInstallCode removedState.code := by
    intro key argumentCount program hlook
    dsimp only [removedState] at hlook
    rw [sptLookup_sptFromAList, sptAListLookup_eq_lookup] at hlook
    have hkey : sptMem key reachable := by
      by_contra hn
      have hnone := lookup_removeWordCode_eq_none_of_not_mem reachable code1 key hn
      rw [hnone] at hlook
      simp at hlook
    have hsame := lookup_removeWordCode_of_reachable reachable code1 key hkey
    have hlookCode1 : List.lookup key code1 = some (argumentCount, program) := by
      rw [hsame] at hlook
      exact hlook
    have hlookState : sptLookup key state.code = some (argumentCount, program) := by
      rw [hcodeEq, sptLookup_sptFromAList, sptAListLookup_eq_lookup]
      exact hlookCode1
    exact hniCode key argumentCount program hlookState
  obtain ⟨s, hev, -, -⟩ := wordRemovalLemma (width := width) (C := C) (F := F)
    callProg state result new_state reachable removedState
    ⟨hEval, hresErr, hrel, hgc, hniProg, hniCode, hcodeRemoved, hdomainProg,
      hcodeClosed⟩
  change ∃ s, evaluate callProg removedState = (result, s)
  exact ⟨s, hev⟩

end Flapjack.Compiler.Backend.WordElim
