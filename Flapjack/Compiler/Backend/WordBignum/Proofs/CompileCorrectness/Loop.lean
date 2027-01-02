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

private theorem loopPost {width : Nat} [NeZero width] {β C F : Type}
    (s1 s2 : MiniState width) (body : Mini (BitVec width)) (vs : List Nat)
    (rec : Bool) (hclock : s1.clock ≠ 0)
    (ih : CompilePost (width := width) (β := β) (C := C) (F := F)
      (if rec then some body else none) (deleteVars vs (decClock s1))
      (.loopBody body) (.inr s2))
    (n l i : Nat) (t1 : WordSemStateFiniteExact width C F)
    (cs2 : β × List (CodeEntry width)) (retVal : WordLocW width)
    (p9 : WordLangProgHOL (BitVec width)) (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (hrel : stateRel s1 t1 cs2 t0 frame) (hpos : 0 < i)
    (hsynAux : syntaxOkAux body)
    (hget : WordSemStateFiniteExact.getVar 0 t1 = some retVal)
    (hgood : goodDimindex width)
    (idx : Nat) (pbody : WordLangProgHOL (BitVec width)) (lb ib : Nat)
    (csBefore : CodeAcc width) (csb : CodeAcc width)
    (hcompileBody : compile idx 2 1 csBefore body = (pbody, lb, ib, csb))
    (hcodeSubsetBody : codeSubset csb cs2)
    (hlookBody : sptLookup idx t1.code = some (1, .seq pbody (.return 0 [0]))) :
    ∃ (t2 : WordSemStateFiniteExact width C F)
      (res : Option (WordSemResult width) × WordSemStateFiniteExact width C F),
      WordSemStateFiniteExact.evaluate
          (.seq (.call (some ([i], ((.ls (), .ln) : WordLangCutsetsHOL),
              (.skip : WordLangProgHOL (BitVec width)), n, l)) (some idx)
              ([] : List Nat) none) p9) t1 = res ∧
        res = WordSemStateFiniteExact.evaluate p9 t2 ∧
        0 < i + 1 ∧ t2.stack = t1.stack ∧
        WordSemStateFiniteExact.getVar 0 t2 = some retVal ∧
        stateRel s2 t2 cs2 t0 frame ∧ t2.code = t1.code := by
  let t5 : WordSemStateFiniteExact width C F :=
    WordSemStateFiniteExact.callEnv [.loc n l] (sptLookup idx t1.stackSize)
      (WordSemStateFiniteExact.pushEnv
        (sptInsert 0 retVal (.ln : Spt (WordLocW width)),
          (.ln : Spt (WordLocW width)))
        none (WordSemStateFiniteExact.decClock t1))
  have hcode5 : t5.code = t1.code := by
    simp [t5, WordSemStateFiniteExact.callEnv, WordSemStateFiniteExact.pushEnv,
      WordSemStateFiniteExact.decClock]
  have hget5 : WordSemStateFiniteExact.getVar 0 t5 = some (.loc n l) := by
    simp only [WordSemStateFiniteExact.getVar, t5, WordSemStateFiniteExact.callEnv]
    rw [sptLookupFromList2]
    simp [sptFromList, sptLookup]
  have hrelS' : stateRel (deleteVars vs (decClock s1)) t5 cs2 t0 frame :=
    stateRel_delete_vars vs (decClock s1) t5 cs2 t0 frame
      (stateRel_after_callEnv_loop s1 t1 cs2 t0 frame [.loc n l]
        (sptLookup idx t1.stackSize)
        (sptInsert 0 retVal (.ln : Spt (WordLocW width)),
          (.ln : Spt (WordLocW width))) hrel)
  have hrecIh : ∀ body0 : Mini (BitVec width),
      (if rec then some body else none) = some body0 →
      ∃ (l' i' : Nat) (cs' : CodeAcc width)
        (p1' : WordLangProgHOL (BitVec width)) (l1' i1' : Nat)
        (cs1' : CodeAcc width),
        compile idx l' i' cs' body0 = (p1', l1', i1', cs1') ∧
          0 < i' ∧ syntaxOkAux body0 ∧ codeSubset cs1' cs2 ∧
          sptLookup idx t5.code = some (1, .seq p1' (.return 0 [0])) := by
    intro body0 hbody
    cases hrecb : rec with
    | false => simp [hrecb] at hbody
    | true =>
        simp [hrecb] at hbody
        subst body0
        refine ⟨2, 1, csBefore, pbody, lb, ib, csb, hcompileBody, by omega,
          hsynAux, hcodeSubsetBody, ?_⟩
        rw [hcode5]
        exact hlookBody
  have hloopIh : ∀ body0 : Mini (BitVec width),
      Mini.loopBody body = Mini.loopBody body0 →
      (.return 0 [0] : WordLangProgHOL (BitVec width)) = .return 0 [0] ∧
        sptLookup idx t5.code = some (1, .seq pbody (.return 0 [0])) := by
    intro body0 heq
    cases heq
    refine ⟨rfl, ?_⟩
    rw [hcode5]
    exact hlookBody
  have hpin : compile idx 2 1 csBefore (.loopBody body) = (pbody, lb, ib, csb) ∧
      stateRel (deleteVars vs (decClock s1)) t5 cs2 t0 frame ∧ 0 < 1 ∧
      syntaxOk (.loopBody body) ∧ codeSubset csb cs2 ∧
      (∀ body0 : Mini (BitVec width),
        (if rec then some body else none) = some body0 →
        ∃ (l' i' : Nat) (cs' : CodeAcc width)
          (p1' : WordLangProgHOL (BitVec width)) (l1' i1' : Nat)
          (cs1' : CodeAcc width),
          compile idx l' i' cs' body0 = (p1', l1', i1', cs1') ∧
            0 < i' ∧ syntaxOkAux body0 ∧ codeSubset cs1' cs2 ∧
            sptLookup idx t5.code = some (1, .seq p1' (.return 0 [0]))) ∧
      (∀ body0 : Mini (BitVec width), Mini.loopBody body = Mini.loopBody body0 →
        (.return 0 [0] : WordLangProgHOL (BitVec width)) = .return 0 [0] ∧
          sptLookup idx t5.code = some (1, .seq pbody (.return 0 [0]))) ∧
      WordSemStateFiniteExact.getVar 0 t5 = some (.loc n l) ∧
      goodDimindex width := by
    refine ⟨?_, hrelS', by omega, ?_, hcodeSubsetBody, hrecIh, hloopIh, hget5,
      hgood⟩
    · rw [compile_loopBody]
      exact hcompileBody
    · simpa [syntaxOk] using hsynAux
  obtain ⟨tBody, resBody, hEvalBodySeq, hMatchBody⟩ :=
    ih idx 2 1 csBefore pbody lb ib csb cs2 t5 (.loc n l) (.return 0 [0]) t0 frame hpin
  dsimp only at hMatchBody
  obtain ⟨hresBody, _, hstackBody, hgetBody, hrelBody, hcodeBody⟩ := hMatchBody
  have hretEval : WordSemStateFiniteExact.evaluate (.return 0 [0]) tBody =
      (some (.result (.loc n l) [.loc n l]),
        WordSemStateFiniteExact.flushState false tBody) := by
    rw [evaluate_return_rebound]
    have hgvars : WordSemStateFiniteExact.getVars [0] tBody = some [.loc n l] := by
      simp [WordSemStateFiniteExact.getVars, hgetBody]
    simp [hgetBody, hgvars]
  have hEvalBody : WordSemStateFiniteExact.evaluate
      (.seq pbody (.return 0 [0])) t5 =
      (some (.result (.loc n l) [.loc n l]),
        WordSemStateFiniteExact.flushState false tBody) := by
    rw [hEvalBodySeq, hresBody, hretEval]
  have hclk : t1.clock ≠ 0 := by
    intro hz
    exact hclock (hrel.1.trans hz)
  have hCallEval := evaluate_loop_call (C := C) (F := F)
    n l i idx pbody t1 tBody t5 retVal hclk hget hlookBody rfl hEvalBody hstackBody
  let tFinal : WordSemStateFiniteExact width C F :=
    WordSemStateFiniteExact.setVars [i] [.loc n l]
      { tBody with
        locals := sptInsert 0 retVal (.ln : Spt (WordLocW width))
        localsSize := (WordSemStateFiniteExact.decClock t1).localsSize
        stack := (WordSemStateFiniteExact.decClock t1).stack }
  have hCallEval' : WordSemStateFiniteExact.evaluate
      (.call (some ([i], ((.ls (), .ln) : WordLangCutsetsHOL),
        (.skip : WordLangProgHOL (BitVec width)), n, l)) (some idx)
        ([] : List Nat) none) t1 = (none, tFinal) := hCallEval
  have hEvalFinal : WordSemStateFiniteExact.evaluate
      (.seq (.call (some ([i], ((.ls (), .ln) : WordLangCutsetsHOL),
          (.skip : WordLangProgHOL (BitVec width)), n, l)) (some idx)
          ([] : List Nat) none) p9) t1 =
      WordSemStateFiniteExact.evaluate p9 tFinal := by
    rw [evaluate_seq_rebound]
    simp only [hCallEval']
  have hgetFinal : WordSemStateFiniteExact.getVar 0 tFinal = some retVal := by
    have hne0 : (0 : Nat) ≠ i := by omega
    have hlocals : tFinal.locals =
        sptInsert i (.loc n l) (sptInsert 0 retVal (.ln : Spt (WordLocW width))) := by
      simp [tFinal, WordSemStateFiniteExact.setVars,
        LoopSemStateFiniteExact.sptAlistInsert]
    simp only [WordSemStateFiniteExact.getVar, hlocals]
    rw [sptLookup_sptInsert_ne i 0 (.loc n l : WordLocW width)
      (sptInsert 0 retVal (.ln : Spt (WordLocW width))) hne0]
    exact sptLookup_sptInsert_same 0 retVal (.ln : Spt (WordLocW width))
  have hrelFinal : stateRel s2 tFinal cs2 t0 frame :=
    stateRel_after_loop_return s2 tBody cs2 t0 frame
      (sptInsert 0 retVal (.ln : Spt (WordLocW width)))
      (WordSemStateFiniteExact.decClock t1).localsSize
      (WordSemStateFiniteExact.decClock t1).stack [i] [.loc n l] hrelBody
  have hcodeFinal : tFinal.code = t1.code := by
    have h1 : tFinal.code = tBody.code := by
      simp [tFinal, WordSemStateFiniteExact.setVars]
    exact h1.trans (hcodeBody.trans hcode5)
  refine ⟨tFinal, WordSemStateFiniteExact.evaluate p9 tFinal, hEvalFinal, ?_⟩
  refine ⟨rfl, by omega, ?_, hgetFinal, ?_, hcodeFinal⟩
  · simp [tFinal, WordSemStateFiniteExact.setVars, WordSemStateFiniteExact.decClock]
  · simpa [tFinal] using hrelFinal

theorem compilePost_loop {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s1 s2 : MiniState width)
    (body : Mini (BitVec width)) (vs : List Nat) (rec : Bool)
    (hclock : s1.clock ≠ 0)
    (ih : CompilePost (width := width) (β := β) (C := C) (F := F)
      (if rec then some body else none) (deleteVars vs (decClock s1))
      (.loopBody body) (.inr s2)) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s1
      (.loop rec vs body) (.inr s2) := by
  intro n l i cs p1c l1c i1c cs1c cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsynAux : syntaxOkAux body := by simpa [syntaxOk, syntaxOkAux] using hsyn
  rw [compile_loop] at hcomp
  cases hc : hasCompiled body cs with
  | inl existing =>
      rw [hc] at hcomp
      simp only at hcomp
      simp only [Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
      subst p1c
      subst l1c
      subst i1c
      subst cs1c
      rw [hasCompiled_eq_HOL] at hc
      obtain ⟨pbody, lb, ib, csBefore, csb, hcompileBody, hcodeSubsetBody,
          hlookBody⟩ :=
        has_compiled_lemma s1 t1 cs2 t0 frame body cs existing ⟨hrel, hc, hsub⟩
      exact loopPost s1 s2 body vs rec hclock ih n l i t1 cs2 retVal p9 t0 frame
        hrel hpos hsynAux hget hgood existing pbody lb ib csBefore csb
        hcompileBody hcodeSubsetBody hlookBody
  | inr index =>
      rw [hc] at hcomp
      simp only at hcomp
      obtain ⟨cbody, clb, cib, ccs, hccomp⟩ :
          ∃ (cb : WordLangProgHOL (BitVec width)) (a b : Nat) (c : CodeAcc width),
            compile index 2 1 (codeAccNext cs) body = (cb, a, b, c) := by
        rcases h : compile index 2 1 (codeAccNext cs) body with ⟨cb, a, b, c⟩
        exact ⟨cb, a, b, c, rfl⟩
      rw [hccomp] at hcomp
      simp only at hcomp
      simp only [Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
      subst p1c
      subst l1c
      subst i1c
      subst cs1c
      have hhcInstHOL : hasCompiledHOL body (install (body, index, cbody) ccs) =
          .inl index := by
        rw [← hasCompiled_eq_HOL]
        unfold hasCompiled install
        rcases ccs with ⟨next, entries⟩
        simp
      obtain ⟨pbody, lb, ib, csBefore, csb, hcompileBody, hcodeSubsetBody,
          hlookBody⟩ :=
        has_compiled_lemma s1 t1 cs2 t0 frame body
          (install (body, index, cbody) ccs) index ⟨hrel, hhcInstHOL, hsub⟩
      exact loopPost s1 s2 body vs rec hclock ih n l i t1 cs2 retVal p9 t0 frame
        hrel hpos hsynAux hget hgood index pbody lb ib csBefore csb
        hcompileBody hcodeSubsetBody hlookBody

end Flapjack.Compiler.Backend.WordBignum
