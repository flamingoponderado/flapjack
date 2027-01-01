module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness
public import Flapjack.Pancake.Semantics.LoopProps.EvalExact

@[expose] public section

/-! Loop and recurse cases of the `compile_thm` proof
(`word_bignumProofScript.sml`), split out of `CompileCorrectness.lean`. -/

namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack
open Flapjack.Misc
open Flapjack.SetSep

private theorem wordSemEnvToList_ln {width : Nat} [NeZero width]
    (p : Nat → Nat → Nat) :
    wordSemEnvToList (.ln : Spt (WordLocW width)) p = ([], fun n => p (n + 1)) := by
  simp [wordSemEnvToList, sptToAList, sptFoldi, Basis.Pure.MlList.sort,
    Basis.Pure.MlList.mergesortTail, Basis.Pure.MlList.mergesortNTail,
    wordSemListRearrange, List.range, List.range.loop]

private theorem sptToAList_insert0 {α : Type} (v : α) :
    sptToAList (sptInsert 0 v (.ln : Spt α)) = [(0, v)] := by
  simp [sptToAList, sptFoldi]

private theorem sptToAList_ls {α : Type} (v : α) :
    sptToAList (.ls v : Spt α) = [(0, v)] := by
  simp [sptToAList, sptFoldi]

private theorem wordSemCutEnvs_ls_ln {α : Type} (locals : Spt α) (retVal : α)
    (hlook : sptLookup 0 locals = some retVal) :
    wordSemCutEnvs ((.ls (), .ln) : WordLangCutsetsHOL) locals =
      some (sptInsert 0 retVal (.ln : Spt α), (.ln : Spt α)) := by
  have hsub1 : LoopSemStateFiniteExact.sptSubsetLive ((.ls () : Spt Unit)) locals := by
    intro key hmem
    rw [sptMem_iff_lookup] at hmem ⊢
    obtain ⟨u, hu⟩ := hmem
    have hk : key = 0 := by
      cases key with
      | zero => rfl
      | succ k => simp [sptLookup] at hu
    subst hk
    exact ⟨retVal, hlook⟩
  have hsub2 : LoopSemStateFiniteExact.sptSubsetLive ((.ln : Spt Unit)) locals := by
    intro key hmem
    rw [sptMem_iff_lookup] at hmem
    obtain ⟨u, hu⟩ := hmem
    simp [sptLookup] at hu
  have hinter1 : sptInter locals ((.ls () : Spt Unit)) =
      sptInsert 0 retVal (.ln : Spt α) := by
    cases locals with
    | ln => simp [sptLookup] at hlook
    | ls v =>
      simp only [sptLookup, ite_true, Option.some.injEq] at hlook
      subst v
      simp [sptInter]
    | bn l r => simp [sptLookup] at hlook
    | bs l v r =>
      simp only [sptLookup, ite_true, Option.some.injEq] at hlook
      subst v
      simp [sptInter]
  have hinter2 : sptInter locals ((.ln : Spt Unit)) = (.ln : Spt α) := by
    cases locals with
    | ln => simp [sptInter]
    | ls _ => simp [sptInter]
    | bn _ _ => simp [sptInter]
    | bs _ _ _ => simp [sptInter]
  unfold wordSemCutEnvs wordSemCutNames
  dsimp only
  rw [ite_eq_left hsub1, ite_eq_left hsub2, hinter1, hinter2]

private theorem sptDomainEqUnion_insert_ln {α : Type} (retVal : α) :
    sptDomainEqUnion (sptInsert 0 retVal (.ln : Spt α))
      (sptInsert 0 retVal (.ln : Spt α)) (.ln : Spt α) := by
  unfold sptDomainEqUnion
  intro k
  simp [sptMem, sptDomain]

private theorem stateRel_after_callEnv_loop {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (args : List (WordLocW width)) (ss : Option Nat)
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (hrel : stateRel s t cs t0 frame) :
    stateRel (decClock s)
      (WordSemStateFiniteExact.callEnv args ss
        (WordSemStateFiniteExact.pushEnv envs none
          (WordSemStateFiniteExact.decClock t)))
      cs t0 frame := by
  unfold stateRel at hrel ⊢
  obtain ⟨hc, hrest⟩ := hrel
  refine ⟨?_, ?_⟩
  · simp only [decClock, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.pushEnv, WordSemStateFiniteExact.decClock]
    omega
  · simpa only [decClock, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.pushEnv, WordSemStateFiniteExact.decClock] using hrest

private theorem stateRel_after_loop_return {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (locals : Spt (WordLocW width)) (localsSize : Option Nat)
    (stack : List (WordSemStackFrame width))
    (names : List Nat) (vals : List (WordLocW width))
    (hrel : stateRel s t cs t0 frame) :
    stateRel s (WordSemStateFiniteExact.setVars names vals
      { t with locals := locals, localsSize := localsSize, stack := stack }) cs t0 frame := by
  simpa only [stateRel, WordSemStateFiniteExact.setVars] using hrel

private theorem evaluate_loop_call {width : Nat} [NeZero width] {C F : Type}
    (n l i idx : Nat) (p1 : WordLangProgHOL (BitVec width))
    (t1 t2 t5 : WordSemStateFiniteExact width C F)
    (retVal : WordLocW width)
    (hclk : t1.clock ≠ 0)
    (hget0 : WordSemStateFiniteExact.getVar 0 t1 = some retVal)
    (hlook : sptLookup idx t1.code = some (1, .seq p1 (.return 0 [0])))
    (ht5 : t5 = WordSemStateFiniteExact.callEnv [.loc n l] (sptLookup idx t1.stackSize)
      (WordSemStateFiniteExact.pushEnv
        (sptInsert 0 retVal (.ln : Spt (WordLocW width)), (.ln : Spt (WordLocW width)))
        none (WordSemStateFiniteExact.decClock t1)))
    (hEvalBody : WordSemStateFiniteExact.evaluate (.seq p1 (.return 0 [0])) t5 =
      (some (.result (.loc n l) [.loc n l]), WordSemStateFiniteExact.flushState false t2))
    (ht2stack : t2.stack = t5.stack) :
    WordSemStateFiniteExact.evaluate
      (.call (some ([i], ((.ls (), .ln) : WordLangCutsetsHOL),
          (WordLangProgHOL.skip : WordLangProgHOL (BitVec width)), n, l))
        (some idx) ([] : List Nat) none) t1 =
      (none, WordSemStateFiniteExact.setVars [i] [.loc n l]
        { t2 with locals := sptInsert 0 retVal (.ln : Spt (WordLocW width)),
                  localsSize := (WordSemStateFiniteExact.decClock t1).localsSize,
                  stack := (WordSemStateFiniteExact.decClock t1).stack }) := by
  subst t5
  let envs : Spt (WordLocW width) × Spt (WordLocW width) :=
    ((.ls retVal : Spt (WordLocW width)), (.ln : Spt (WordLocW width)))
  have hcut : wordSemCutEnvs ((.ls (), .ln) : WordLangCutsetsHOL) t1.locals = some envs := by
    have hget0' : sptLookup 0 t1.locals = some retVal := by
      simpa [WordSemStateFiniteExact.getVar] using hget0
    simpa [envs, sptInsert] using wordSemCutEnvs_ls_ln t1.locals retVal hget0'
  have hfind : wordSemFindCode (some idx)
      (wordSemAddRetLoc (some ([i], ((.ls (), .ln) : WordLangCutsetsHOL),
        (WordLangProgHOL.skip : WordLangProgHOL (BitVec width)), n, l))
        ([] : List (WordLocW width)))
      t1.code t1.stackSize =
      some ([.loc n l], .seq p1 (.return 0 [0]), sptLookup idx t1.stackSize) := by
    simp [wordSemAddRetLoc, wordSemFindCode, hlook]
  have hgv : WordSemStateFiniteExact.getVars ([] : List Nat) t1 = some [] := rfl
  have hbad : wordSemBadDestArgs (some idx) ([] : List Nat) = false := by
    simp [wordSemBadDestArgs]
  have hdom : ¬ sptDomainEmpty ((.ls () : Spt Unit)) := by
    intro h
    exact (h 0) (by simp [sptMem, sptDomain, sptLookup])
  have hEvalBody' : WordSemStateFiniteExact.evaluate (.seq p1 (.return 0 [0]))
      (WordSemStateFiniteExact.callEnv [.loc n l] (sptLookup idx t1.stackSize)
        (WordSemStateFiniteExact.pushEnv envs none
          (WordSemStateFiniteExact.decClock t1))) =
      (some (.result (.loc n l) [.loc n l]),
        WordSemStateFiniteExact.flushState false t2) := by
    simpa [envs, sptInsert] using hEvalBody
  have ht2stack' : t2.stack =
      (WordSemStateFiniteExact.callEnv [.loc n l] (sptLookup idx t1.stackSize)
        (WordSemStateFiniteExact.pushEnv envs none
          (WordSemStateFiniteExact.decClock t1))).stack := by
    simpa [envs, sptInsert] using ht2stack
  have hstack5 : (WordSemStateFiniteExact.callEnv [.loc n l] (sptLookup idx t1.stackSize)
      (WordSemStateFiniteExact.pushEnv envs none
        (WordSemStateFiniteExact.decClock t1))).stack =
      .stackFrame (WordSemStateFiniteExact.decClock t1).localsSize
        [(0, retVal)] []
        (none : Option (Nat × Nat × Nat)) ::
        (WordSemStateFiniteExact.decClock t1).stack := by
    simp [envs, WordSemStateFiniteExact.callEnv, WordSemStateFiniteExact.pushEnv,
      WordSemStateFiniteExact.decClock, sptToAList_ls, wordSemEnvToList_ln]
  have hstackT2 : t2.stack =
      .stackFrame (WordSemStateFiniteExact.decClock t1).localsSize
        [(0, retVal)] []
        (none : Option (Nat × Nat × Nat)) ::
        (WordSemStateFiniteExact.decClock t1).stack := by
    rw [ht2stack']
    exact hstack5
  let tOut : WordSemStateFiniteExact width C F :=
    { t2 with locals := (.ls retVal : Spt (WordLocW width)),
              localsSize := (WordSemStateFiniteExact.decClock t1).localsSize,
              stack := (WordSemStateFiniteExact.decClock t1).stack }
  have hpop : WordSemStateFiniteExact.popEnv
      (WordSemStateFiniteExact.flushState false t2) = some tOut := by
    unfold WordSemStateFiniteExact.popEnv
    simp only [WordSemStateFiniteExact.flushState, hstackT2]
    simp [tOut, sptFromAList, sptUnion]
  have hdomEq : sptDomainEqUnion tOut.locals envs.1 envs.2 := by
    simpa [tOut, envs, sptInsert] using
      sptDomainEqUnion_insert_ln (α := WordLocW width) retVal
  have hskip := (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).1 (WordSemStateFiniteExact.setVars [i] [.loc n l] tOut)
  have hcall := (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t1
    (some ([i], ((.ls (), .ln) : WordLangCutsetsHOL),
      (WordLangProgHOL.skip : WordLangProgHOL (BitVec width)), n, l))
    none (some idx) ([] : List Nat)
  rw [hcall]
  simp [hgv, hbad, hfind, hdom, hclk, hcut, envs, hEvalBody', hpop, hdomEq, hskip]
  rfl

end Flapjack.Compiler.Backend.WordBignum
