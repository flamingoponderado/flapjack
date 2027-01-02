module

public import Flapjack.Compiler.Backend.LabFilter.Proofs.ControlCases
public import Flapjack.Compiler.Backend.LabSem.MemOperandProps

@[expose] public section

/-! The cases of `filter_correct` for the instructions that HOL does not have: `ext` and
`jumpCmpMem`. -/

namespace Flapjack.Compiler.Backend.LabFilter.Proofs
open Flapjack Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Backend.LabSem Flapjack.Compiler.Backend.LabFilter
open Flapjack.Compiler.Backend.LabToTarget.FilterSkip

variable {width : Nat} [NeZero width] {C F : Type}

/-- The position of the same line in the code before the filter, and the run up to it. -/
private theorem skipsBefore (s1 t1 : Flapjack.Compiler.Backend.LabSem.State width C F)
    (hrel : stateRel s1 t1) {line : LabLineHOL width} (hfetch : asmFetch s1 = some line) :
    s1.clock = t1.clock ∧ ∃ count, asmFetchAux (t1.pc + count) t1.code = some line ∧
      allSkips t1.pc t1.code count ∧
      ∀ extra, evaluate { t1 with clock := s1.clock + (extra + count) } =
        evaluate { t1 with pc := t1.pc + count, clock := t1.clock + extra } := by
  obtain ⟨⟨_, hs, _⟩, hfailed⟩ := hrel
  have hclock : s1.clock = t1.clock := by rw [hs]
  have hf : asmFetchAux (adjustPc t1.pc t1.code) (filterSkip t1.code) = some line := by
    simpa only [hs, asmFetch] using hfetch
  obtain ⟨count, halign, hskips⟩ := asmFetchAuxEq2 t1.pc t1.code _ hf
  refine ⟨hclock, count, halign, hskips, fun extra => ?_⟩
  have h := allSkipsEvaluate count { t1 with clock := t1.clock + extra } ⟨hskips, hfailed⟩ 0
  simpa only [Nat.add_zero, hclock, Nat.add_assoc] using h

theorem filterCorrectExt (s1 t1 : Flapjack.Compiler.Backend.LabSem.State width C F)
    (res : MachineResult) (s2 : Flapjack.Compiler.Backend.LabSem.State width C F)
    (instruction : AsmExt) (bytes : List (BitVec 8)) (len : Nat)
    (heval : evaluate s1 = (res, s2)) (hrel : stateRel s1 t1)
    (hfailed : t1.failed = false)
    (hfetch : asmFetch s1 = some (.asm (.asmi (.ext instruction)) bytes len))
    (ih : s1.clock ≠ 0 → ∀ (target : Flapjack.Compiler.Backend.LabSem.State width C F)
        (result : MachineResult) (final : Flapjack.Compiler.Backend.LabSem.State width C F),
      evaluate (incPc (decClock (asmExt instruction s1))) = (result, final) →
      stateRel (incPc (decClock (asmExt instruction s1))) target → target.failed = false →
      ∃ extra t2, evaluate { target with
        clock := (incPc (decClock (asmExt instruction s1))).clock + extra } = (result, t2) ∧
        final.ffi = t2.ffi) :
    ∃ extra t2, evaluate { t1 with clock := s1.clock + extra } = (res, t2) ∧ s2.ffi = t2.ffi := by
  by_cases hc : s1.clock = 0
  · exact filterCorrectClockZero s1 t1 res s2 heval hrel hfailed hc
  obtain ⟨hclock, count, halign, hskips, hrun⟩ := skipsBefore s1 t1 hrel hfetch
  have htclock : ∀ extra, t1.clock + extra ≠ 0 := fun extra => by omega
  have he := heval
  rw [evaluate] at he
  simp only [hc, ↓reduceIte, hfetch] at he
  obtain ⟨⟨sourceCompile, hs, hcompile⟩, -⟩ := id hrel
  have hs1 : asmExt instruction s1 = { asmExt instruction t1 with
      pc := s1.pc, code := s1.code, compile := s1.compile, compileOracle := s1.compileOracle
      clock := s1.clock } := by
    conv_lhs => rw [hs]
    have h := asmExt_reframe instruction t1 (adjustPc t1.pc t1.code) (filterSkip t1.code)
      sourceCompile (fun n => ((t1.compileOracle n).1, filterSkip (t1.compileOracle n).2)) t1.clock
    refine h.trans ?_
    rw [hs]
  have ht1 := fun extra => asmExt_reframe instruction t1 (t1.pc + count) t1.code t1.compile
    t1.compileOracle (t1.clock + extra)
  have hconsts := asmExtConsts instruction t1
  have step : ∀ extra, evaluate { t1 with clock := s1.clock + (extra + count) } =
      if (asmExt instruction t1).failed then
        (.error, { t1 with pc := t1.pc + count, clock := t1.clock + extra })
      else evaluate (incPc (decClock { asmExt instruction t1 with
        pc := t1.pc + count, code := t1.code, compile := t1.compile
        compileOracle := t1.compileOracle, clock := t1.clock + extra })) := by
    intro extra
    rw [hrun, evaluate]
    simp only [htclock extra, ↓reduceIte, asmFetch, halign]
    have h := ht1 extra
    simp only at h
    rw [h]
  have hfe : (asmExt instruction s1).failed = (asmExt instruction t1).failed := by rw [hs1]
  cases hok : (asmExt instruction t1).failed with
  | true =>
    simp only [hfe, hok, ↓reduceIte, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨0 + count, _, (step 0).trans (by rw [hok]; rfl), ?_⟩
    rw [hs]
  | false =>
    simp only [hfe, hok, Bool.false_eq_true, ↓reduceIte] at he
    have hn : stateRel (incPc (decClock (asmExt instruction s1)))
        (incPc (decClock { asmExt instruction t1 with
          pc := t1.pc + count, code := t1.code, compile := t1.compile
          compileOracle := t1.compileOracle })) := by
      refine ⟨⟨sourceCompile, ?_, hcompile⟩, hok⟩
      rw [hs1]
      have hadj := adjustPcAllSkips count t1.pc t1.code hskips
      simp only [incPc, decClock, hconsts.2.2.1]
      rw [hs]
      simp only [← hadj]
    obtain ⟨extra, t2, hfinal, hffi⟩ := ih hc _ res s2 he hn hok
    refine ⟨extra + count, t2, (step extra).trans ?_, hffi⟩
    rw [hok]
    refine Eq.trans ?_ hfinal
    have hk : (incPc (decClock (asmExt instruction s1))).clock + extra = t1.clock + extra - 1 := by
      simp only [incPc, decClock, (asmExtConsts instruction s1).2.2.1, hclock]
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, hk]
    rfl

theorem filterCorrectJumpCmpMem (s1 t1 : Flapjack.Compiler.Backend.LabSem.State width C F)
    (res : MachineResult) (s2 : Flapjack.Compiler.Backend.LabSem.State width C F)
    (comparison : HolCmp) (operands : MemCompare) (label : Lab) (position : BitVec width)
    (bytes : List (BitVec 8)) (len : Nat)
    (heval : evaluate s1 = (res, s2)) (hrel : stateRel s1 t1)
    (hfailed : t1.failed = false)
    (hfetch : asmFetch s1 =
      some (.labAsm (.jumpCmpMem comparison operands label) position bytes len))
    (ih : s1.clock ≠ 0 → ∀ next, (next = incPc (decClock s1) ∨ ∃ pc, next = updPc pc (decClock s1)) →
      ∀ (target : Flapjack.Compiler.Backend.LabSem.State width C F)
        (result : MachineResult) (final : Flapjack.Compiler.Backend.LabSem.State width C F),
      evaluate next = (result, final) → stateRel next target → target.failed = false →
      ∃ extra t2, evaluate { target with clock := next.clock + extra } = (result, t2) ∧
        final.ffi = t2.ffi) :
    ∃ extra t2, evaluate { t1 with clock := s1.clock + extra } = (res, t2) ∧ s2.ffi = t2.ffi := by
  by_cases hc : s1.clock = 0
  · exact filterCorrectClockZero s1 t1 res s2 heval hrel hfailed hc
  obtain ⟨hclock, count, halign, hskips, hrun⟩ := skipsBefore s1 t1 hrel hfetch
  have htclock : ∀ extra, t1.clock + extra ≠ 0 := fun extra => by omega
  have he := heval
  rw [evaluate] at he
  simp only [hc, ↓reduceIte, hfetch] at he
  have hs : ∃ sourceCompile, s1 = { t1 with
      code := filterSkip t1.code
      pc := adjustPc t1.pc t1.code
      compileOracle := (fun n => ((t1.compileOracle n).1, filterSkip (t1.compileOracle n).2))
      compile := sourceCompile } := ⟨_, hrel.1.choose_spec.1⟩
  obtain ⟨sourceCompile, hs⟩ := hs
  have hcmp1 : memCompare comparison operands s1 = memCompare comparison operands t1 :=
    memCompare_congr _ _ _ _ (fun r _ => by rw [hs]) (by rw [hs]) (by rw [hs]) (by rw [hs])
      (by rw [hs])
  have hcmp2 : ∀ extra, memCompare comparison operands
      { t1 with pc := t1.pc + count, clock := t1.clock + extra } =
        memCompare comparison operands t1 :=
    fun extra => memCompare_congr _ _ _ _ (fun _ _ => rfl) rfl rfl rfl rfl
  have hget : ∀ extra, getPcValue label
      { t1 with pc := t1.pc + count, clock := t1.clock + extra } = getPcValue label t1 := by
    intro extra; cases label; rfl
  have hffi1 : s1.ffi = t1.ffi := by rw [hs]
  have step : ∀ extra, evaluate { t1 with clock := s1.clock + (extra + count) } =
      match memCompare comparison operands t1 with
      | none => (.error, { t1 with pc := t1.pc + count, clock := t1.clock + extra })
      | some false => evaluate (incPc (decClock
          { t1 with pc := t1.pc + count, clock := t1.clock + extra }))
      | some true =>
          match getPcValue label t1 with
          | none => (.error, { t1 with pc := t1.pc + count, clock := t1.clock + extra })
          | some pc => evaluate (updPc pc (decClock
              { t1 with pc := t1.pc + count, clock := t1.clock + extra })) := by
    intro extra
    rw [hrun, evaluate]
    simp only [htclock extra, ↓reduceIte, asmFetch, halign, hcmp2, hget]
    cases memCompare comparison operands t1 with
    | none => rfl
    | some taken => cases taken <;> cases getPcValue label t1 <;> rfl
  rw [hcmp1] at he
  cases hv : memCompare comparison operands t1 with
  | none =>
    simp only [hv, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨0 + count, { t1 with pc := t1.pc + count, clock := t1.clock + 0 },
      (step 0).trans (by rw [hv]), hffi1⟩
  | some taken =>
    cases taken with
    | false =>
      simp only [hv] at he
      have hn := relatedIncSuccessor s1 t1 count hrel hskips
      obtain ⟨extra, t2, hfinal, hffi⟩ := ih hc _ (.inl rfl) _ res s2 he hn hn.2
      refine ⟨extra + count, t2, (step extra).trans ?_, hffi⟩
      rw [hv]
      refine Eq.trans ?_ hfinal
      have hk : (incPc (decClock s1)).clock + extra = t1.clock + extra - 1 := by
        simp only [incPc, decClock]; omega
      simp only [hk]
      rfl
    | true =>
      simp only [hv] at he
      cases hp : getPcValue label s1 with
      | none =>
        simp only [hp, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨0 + count, { t1 with pc := t1.pc + count, clock := t1.clock + 0 }, (step 0).trans ?_, hffi1⟩
        rw [hv, relatedGetPcNone label _ t1 hrel hp]
      | some pc =>
        simp only [hp] at he
        obtain ⟨originalPc, htarget, hpc⟩ := relatedGetPcSome label s1 t1 pc hrel hp
        have hn := relatedJumpSuccessor s1 t1 pc originalPc hrel hpc
        obtain ⟨extra, t2, hfinal, hffi⟩ := ih hc _ (.inr ⟨pc, rfl⟩) _ res s2 he hn hn.2
        refine ⟨extra + count, t2, (step extra).trans ?_, hffi⟩
        rw [hv, htarget]
        refine Eq.trans ?_ hfinal
        have hk : (updPc pc (decClock s1)).clock + extra = t1.clock + extra - 1 := by
          simp only [updPc, decClock]; omega
        simp only [hk]
        rfl

end Flapjack.Compiler.Backend.LabFilter.Proofs
