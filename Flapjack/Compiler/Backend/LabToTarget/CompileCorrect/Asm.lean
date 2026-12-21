module

public import Flapjack.Compiler.Backend.LabToTarget.CompileCorrect.Step
public import Flapjack.Compiler.Backend.LabToTarget.InstLemma
public import Flapjack.Compiler.Backend.LabToTarget.AlignedPosVal

@[expose] public section

/-! `Asm` cases of the original `compile_correct`
(lab_to_targetProofScript.sml:7560-7717): `Asmi (Inst i)` and
`Asmi (JumpReg r)`. Hypotheses are the source theorem's together with exactly
the `evaluate_ind` induction hypothesis of the instruction's recursive call. -/
namespace Flapjack.Compiler.Backend.LabToTarget
open Flapjack Flapjack.Compiler.Encoders Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Encoders.AsmSem Flapjack.Compiler.Encoders.AsmProps
open Flapjack.Compiler.Backend.LabSem Flapjack.Compiler.Backend.Semantics.TargetProps
open Flapjack.Compiler.Backend.LabLang

@[hol "cakeml/compiler/backend/proofs/lab_to_targetProofScript.sml" "compile_correct"
  (words_as_type_indexed_bitvec)]
theorem compileCorrect_asmInst {width : Nat} [NeZero width] {S Q F : Type}
    (s1 : Flapjack.Compiler.Backend.LabSem.State width Config F) (i : HolInst width) (bytes : List (BitVec 8)) (n : Nat)
    (hclock : s1.clock ≠ 0) (hfetch : asmFetch s1 = some (.asm (.asmi (.inst i)) bytes n))
    (ih : ¬ (asmInst i s1).failed → CompileCorrectFor S Q (incPc (decClock (asmInst i s1)))) :
    CompileCorrectFor S Q s1 := by
  rintro res mc s2 code2 labs t1 ms1 p ⟨ht, hev, hres, hec, hrel⟩
  rw [evaluate] at hev
  simp only [hclock, ↓reduceIte, hfetch] at hev
  by_cases hf : (asmInst i s1).failed = true
  · simp only [hf, ↓reduceIte, Prod.mk.injEq] at hev; exact absurd hev.1.symm hres
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hev
    obtain ⟨bytes', len', hok, hmem, hpos, hdis⟩ :=
      fetchedAsmLine hrel hfetch (by intro op re a h; cases h)
    simp only [lineOk, cbwToAsmHOL] at hok
    obtain ⟨htf, hout, hpost⟩ := instLemma i s1 mc code2 labs p t1 ms1 bytes' ms1
      ⟨hf, hrel, hpos⟩
    obtain ⟨l, ms2, hl⟩ := stepNopOfLine s1.ffi hrel hec (.inst i) bytes' hmem hok.1 hok.2.2 hdis
      (by simpa [asmUpd, AsmSem.updPc] using htf)
      (fun a ha => by simpa [asmUpd, AsmSem.updPc] using hout a ha) (by intro x h; cases h)
    have hrel1 := (instLemma i s1 mc code2 labs p t1 ms1 bytes' ms2 ⟨hf, hrel, hpos⟩).2.2
      (hl 0).2.2.1
    have hrel' := stateRel_shiftInterfer _ _ _ _ _ _ _ l hrel1
    obtain ⟨hpc, hcode, hcl, hffi, hio, hiofp, hcc, hccfp, -⟩ := asmInstConsts i s1
    exact compileCorrect_step (s1' := incPc (decClock (asmInst i s1))) ht hec hclock
      (fun k => ⟨(hl k).1, (hl k).2.1⟩) (hl 0).2.2.2
      ⟨by simp [incPc, decClock, hcl], hffi, hio, hiofp, hcc, hccfp⟩ hrel' hev hres (ih hf)

/-- Aligned words sum to an aligned word, derived from the tagged HOL
`aligned_add_sub_cor`. -/
theorem holAligned_add {width : Nat} [NeZero width] (a : Nat) (x y : BitVec width)
    (hx : holAligned a x = true) (hy : holAligned a y = true) : holAligned a (x + y) = true :=
  (holAligned_add_sub_cor a x y ⟨hx, hy⟩).1

/-- The `state_rel` mask form of code-base alignment, derived from the tagged
HOL `aligned_bitwise_and`. -/
theorem holAligned_of_and_mask {width : Nat} [NeZero width] (a : Nat) (p : BitVec width)
    (h : (p &&& BitVec.ofNat width (2 ^ a - 1)) = 0) : holAligned a p = true :=
  (holAligned_and a p).mpr h

/-- Every code position relative to the code base is an aligned jump
target; Flapjack infrastructure for the `JumpReg` alignment obligation. -/
theorem stateRel_aligned_target {width : Nat} [NeZero width] {S Q F : Type}
    {mc : MachineConfig width S Q} {code2 : LabProgHOL width} {labs : Spt (Spt Nat)}
    {p : BitVec width} {s1 : LabSem.State width Config F} {t1 : AsmState width} {ms1 : S}
    (hrel : stateRel (mc, code2, labs, p) s1 t1 ms1) (hec : encoderCorrect mc.target)
    (pc : Nat) :
    holAligned mc.target.config.codeAlignment (p + BitVec.ofNat width (posVal pc 0 code2)) =
      true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, c42, -, -, c45, -, c47, -⟩ := hrel
  rw [c45] at c42
  refine holAligned_add _ _ _ (holAligned_of_and_mask _ _ c42) ?_
  exact allEncOk_aligned_posVal mc labs code2 pc _ ⟨c47, fun ho =>
    hasOddInst_alignment _ labs _ 0 code2 ⟨hec.1.1, c47, ho⟩, hec⟩

@[hol "cakeml/compiler/backend/proofs/lab_to_targetProofScript.sml" "compile_correct"
  (words_as_type_indexed_bitvec)]
theorem compileCorrect_jumpReg {width : Nat} [NeZero width] {S Q F : Type}
    (s1 : Flapjack.Compiler.Backend.LabSem.State width Config F) (r : Nat) (bytes : List (BitVec 8)) (n : Nat)
    (hclock : s1.clock ≠ 0) (hfetch : asmFetch s1 = some (.asm (.asmi (.jumpReg r)) bytes n))
    (ih : ∀ n1 n2 pc, s1.regs r = .loc n1 n2 → locToPc n1 n2 s1.code = some pc →
      CompileCorrectFor S Q (updPc pc (decClock s1))) :
    CompileCorrectFor S Q s1 := by
  rintro res mc s2 code2 labs t1 ms1 p ⟨ht, hev, hres, hec, hrel⟩
  rw [evaluate] at hev
  simp only [hclock, ↓reduceIte, hfetch] at hev
  cases hr : s1.regs r with
  | word _ => simp only [hr, Prod.mk.injEq] at hev; exact absurd hev.1.symm hres
  | loc n1 n2 =>
    simp only [hr] at hev
    cases hpc : locToPc n1 n2 s1.code with
    | none => simp only [hpc, Prod.mk.injEq] at hev; exact absurd hev.1.symm hres
    | some pc =>
      simp only [hpc] at hev
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        c28, c29, c30, c31, -, -, -, -, -, -, -, ht1f, -, -, -, -, -, c45, -⟩ := id hrel
      have hreg : t1.regs r = p + BitVec.ofNat width (posVal pc 0 code2) := by
        have := c30 r
        rw [hr] at this
        simp only [wordLocVal, c28 n1 n2 pc hpc, Option.some.injEq] at this
        exact this.symm
      obtain ⟨bytes', len', hok, hmem, hpos, hdis⟩ :=
        fetchedAsmLine hrel hfetch (by intro op re a h; cases h)
      simp only [lineOk, cbwToAsmHOL] at hok
      have hal := stateRel_aligned_target hrel hec pc
      obtain ⟨l, ms2, hl⟩ := stepOfLine s1.ffi hrel hec _ bytes' hmem hok.1 hok.2.2 hdis
        (by simp [asmUpd, AsmSem.updPc, AsmSem.assertState, AsmSem.readReg, hreg, c45, hal, ht1f])
      have htrel := (hl 0).2.2.1
      simp only [asmUpd, AsmSem.updPc, AsmSem.assertState, AsmSem.readReg, hreg, c45, hal,
        Bool.not_true, Bool.false_or, ht1f] at htrel
      have hrel' := stateRel_shiftInterfer _ _ _ _ _ _ _ l
        (stateRel_frame hrel s1.regs s1.fpRegs s1.memory pc (s1.clock - 1) t1.regs t1.fpRegs
          t1.mem _ htrel c30 c29 (fun x hx => (c31 x hx).2.2) (fun _ _ => rfl) rfl)
      exact compileCorrect_step (s1' := LabSem.updPc pc (decClock s1)) ht hec hclock
        (fun k => ⟨(hl k).1, (hl k).2.1⟩) (hl 0).2.2.2
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hrel' hev hres (ih n1 n2 pc hr hpc)

end Flapjack.Compiler.Backend.LabToTarget
