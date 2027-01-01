module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Common

@[expose] public section

/-!
# `storeConsts` case of `word_removal_lemma`

The constant-write memory update and local-variable writes keep the state
relation by `wordStateRel_constWrites`, `wordStateRel_unsetVar` and
`wordStateRel_setVar_word`.
-/

namespace Flapjack.Compiler.Backend.WordElim

open WordSemStateFiniteExact

theorem wordRemoval_StoreConsts {width : Nat} [NeZero width] {C : Type} {F : Type}
    (t1 t2 addr offset : Nat) (words : List (Bool × BitVec width))
    (s : WordSemStateFiniteExact width C F) :
    removalPost (width := width) (C := C) (F := F)
      (.storeConsts t1 t2 addr offset words) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  rw [WordSemStateFiniteExact.evaluate] at hEval
  cases ha : getVar addr s with
  | none =>
      simp only [ha, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some va =>
      cases va with
      | loc block off =>
          simp only [ha, Prod.mk.injEq] at hEval
          exact absurd hEval.1.symm hresErr
      | word a =>
          cases ho : getVar offset s with
          | none =>
              simp only [ha, ho, Prod.mk.injEq] at hEval
              exact absurd hEval.1.symm hresErr
          | some vo =>
              cases vo with
              | loc block off =>
                  simp only [ha, ho, Prod.mk.injEq] at hEval
                  exact absurd hEval.1.symm hresErr
              | word off =>
                  by_cases hca : wordSemConstAddresses a words s.mdomain = true
                  · have hnot : ¬ (¬ wordSemConstAddresses a words s.mdomain = true) := by
                      intro h
                      exact h hca
                    simp only [ha, ho] at hEval
                    rw [ite_eq_right hnot] at hEval
                    simp only [Prod.mk.injEq] at hEval
                    rcases hEval with ⟨rfl, rfl⟩
                    have haddrT : getVar addr removedState = some (.word a) := by
                      rw [wordStateRel_getVar reachable s removedState addr hrel]
                      exact ha
                    have hoffsetT : getVar offset removedState = some (.word off) := by
                      rw [wordStateRel_getVar reachable s removedState offset hrel]
                      exact ho
                    have hmdomainT := wordStateRel_mdomain_eq hrel
                    have hcaT : wordSemConstAddresses a words removedState.mdomain = true := by
                      rw [hmdomainT]
                      exact hca
                    have hnotT :
                        ¬ (¬ wordSemConstAddresses a words removedState.mdomain = true) := by
                      intro h
                      exact h hcaT
                    let tMem : WordSemStateFiniteExact width C F :=
                      { removedState with
                        memory := wordSemConstWrites a off words removedState.memory }
                    let rpre : WordSemStateFiniteExact width C F :=
                      unsetVar t1 (unsetVar t2 tMem)
                    let rpost : WordSemStateFiniteExact width C F :=
                      setVar offset (.word off) rpre
                    let rState : WordSemStateFiniteExact width C F :=
                      setVar addr
                        (.word (a + wordSemBytesInWord * BitVec.ofNat width words.length)) rpost
                    have hEvalT : evaluate (.storeConsts t1 t2 addr offset words) removedState =
                        (none, rState) := by
                      rw [WordSemStateFiniteExact.evaluate]
                      simp only [haddrT, hoffsetT]
                      rw [ite_eq_right hnotT]
                    have hrel1 : wordStateRel reachable
                        { s with memory := wordSemConstWrites a off words s.memory }
                        tMem :=
                      wordStateRel_constWrites reachable s removedState a off words hrel
                    let sMem : WordSemStateFiniteExact width C F :=
                      { s with memory := wordSemConstWrites a off words s.memory }
                    let spre : WordSemStateFiniteExact width C F :=
                      unsetVar t1 (unsetVar t2 sMem)
                    let spost : WordSemStateFiniteExact width C F :=
                      setVar offset (.word off) spre
                    let sState : WordSemStateFiniteExact width C F :=
                      setVar addr
                        (.word (a + wordSemBytesInWord * BitVec.ofNat width words.length)) spost
                    have hrel2 := wordStateRel_unsetVar reachable sMem tMem t2 hrel1
                    have hrel3 := wordStateRel_unsetVar reachable (unsetVar t2 sMem)
                      (unsetVar t2 tMem) t1 hrel2
                    have hrel4 := wordStateRel_setVar_word reachable
                      (unsetVar t1 (unsetVar t2 sMem)) (unsetVar t1 (unsetVar t2 tMem))
                      offset off hrel3
                    have hrel5 := wordStateRel_setVar_word reachable spost rpost addr
                      (a + wordSemBytesInWord * BitVec.ofNat width words.length) hrel4
                    refine ⟨rState, hEvalT, ?_, ?_⟩
                    · simpa only [sState, spost, spre, sMem] using hrel5
                    · simp [destResultLoc]
                  · have hcond : ¬ wordSemConstAddresses a words s.mdomain = true := hca
                    simp only [ha, ho] at hEval
                    rw [ite_eq_left hcond] at hEval
                    simp only [Prod.mk.injEq] at hEval
                    exact absurd hEval.1.symm hresErr

end Flapjack.Compiler.Backend.WordElim
