module

public import Flapjack.Compiler.Backend.LabToTarget.InstLemma
public import Flapjack.Compiler.Backend.LabToTarget.WordCmp
public import Flapjack.Compiler.Backend.LabSem.MemOperandProps

@[expose] public section

/-!
# The instructions with an operand in memory, source and target

The counterparts of `instLemma` and `wordCmp_lemma` for `asmExt` and `memCompare`. Both come from
the lemmas for loads and stores.
-/

namespace Flapjack.Compiler.Backend.LabToTarget

open Flapjack Flapjack.Compiler.Encoders Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Encoders.AsmSem Flapjack.Compiler.Encoders.AsmProps
open Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabLang

variable {width : Nat} [NeZero width] {C F : Type} {p : BitVec width} {labs : Spt (Spt Nat)}
  {s1 : LabSem.State width C F} {t1 : AsmState width}

theorem loadValue_sim (h : MemCtx p labs s1 t1) {operator : HolMemop} (hop : operator ≠ .loadU)
    {base : Nat} {offset : Int} {value : WordLocW width}
    (hv : LabSem.loadValue operator base offset s1 = some value) :
    (AsmSem.loadValue operator base offset t1).2.failed = false ∧
      wordLocVal p labs value = some (AsmSem.loadValue operator base offset t1).1 := by
  simp only [LabSem.loadValue] at hv
  split at hv
  · simp at hv
  · rename_i hf
    obtain ⟨h1, -, h3, -⟩ := instSim_mem h operator (fun he => absurd he hop) base
      (.addr base (BitVec.ofInt width offset)) hf
    refine ⟨Bool.eq_false_iff.mpr h1, ?_⟩
    rw [← Option.some.inj hv]
    exact h3 base

/-- Comparisons other than `test` need two words. -/
theorem wordCmp_words {cmp : HolCmp} (hcmp : (cmp == .test || cmp == .notTest) = false)
    {left right : WordLocW width} {x : Bool} (h : wordSemWordCmp cmp left right = some x) :
    ∃ a b, left = .word a ∧ right = .word b ∧ x = wordCmpHOL cmp a b := by
  cases left <;> cases right <;> cases cmp <;> simp_all [wordSemWordCmp]

theorem memCompare_sim (h : MemCtx p labs s1 t1) {cmp : HolCmp} {operands : MemCompare}
    {config : AsmConfigExact width} (hok : asmMemCompareOk cmp operands config = true) {x : Bool}
    (hc : memCompare cmp operands s1 = some x) :
    (memCompareValues operands t1).2.failed = false ∧
      x = wordCmpHOL cmp (memCompareValues operands t1).1.1 (memCompareValues operands t1).1.2 := by
  have word : ∀ {v : WordLocW width} {a b : BitVec width}, wordLocVal p labs v = some b →
      v = .word a → b = a := by
    rintro v a b h1 rfl
    exact (Option.some.inj h1).symm
  cases operands with
  | byteImm base offset value =>
    have hcmp : (cmp == .test || cmp == .notTest) = false := by
      cases cmp <;> simp [asmMemCompareOk] at hok <;> rfl
    simp only [memCompare] at hc
    cases hv : LabSem.loadValue .load8 base offset s1 with
    | none => simp [hv] at hc
    | some left =>
      simp only [hv] at hc
      obtain ⟨h1, h2⟩ := loadValue_sim h (by simp) hv
      obtain ⟨a, b, ha, hb, hx⟩ := wordCmp_words hcmp hc
      refine ⟨h1, ?_⟩
      simp only [memCompareValues]
      rw [word h2 ha, hx, WordLocW.word.inj hb]
  | memReg base offset register =>
    have hcmp : (cmp == .test || cmp == .notTest) = false := by
      cases cmp <;> simp [asmMemCompareOk] at hok <;> rfl
    simp only [memCompare] at hc
    cases hv : LabSem.loadValue .load base offset s1 with
    | none => simp [hv] at hc
    | some left =>
      simp only [hv] at hc
      obtain ⟨h1, h2⟩ := loadValue_sim h (by simp) hv
      obtain ⟨a, b, ha, hb, hx⟩ := wordCmp_words hcmp hc
      refine ⟨h1, ?_⟩
      simp only [memCompareValues, readReg]
      rw [word h2 ha, hx, word (h.regs register) hb]
  | regMem register base offset =>
    have hcmp : (cmp == .test || cmp == .notTest) = false := by
      cases cmp <;> simp [asmMemCompareOk] at hok <;> rfl
    simp only [memCompare] at hc
    cases hv : LabSem.loadValue .load base offset s1 with
    | none => simp [hv] at hc
    | some right =>
      simp only [hv] at hc
      obtain ⟨h1, h2⟩ := loadValue_sim h (by simp) hv
      obtain ⟨a, b, ha, hb, hx⟩ := wordCmp_words hcmp hc
      refine ⟨h1, ?_⟩
      simp only [memCompareValues, readReg]
      rw [word h2 hb, hx, word (h.regs register) ha]

/-- The store of a constant is the store of a register that has the constant. -/
theorem asmExt_sim (h : MemCtx p labs s1 t1) (instruction : AsmExt)
    (hf : ¬ (asmExt instruction s1).failed) :
    ¬ (extUpd instruction t1).failed ∧
    (∀ a, ¬ s1.memDomain a = true → (extUpd instruction t1).mem a = t1.mem a) ∧
    (∀ a, s1.memDomain (holByteAlign a) = true →
      wordLocValByte p labs (asmExt instruction s1).memory a s1.be =
        some ((extUpd instruction t1).mem a)) := by
  cases instruction with
  | storeImm base offset value =>
    have hne : base ≠ base + 1 := by omega
    let s := LabSem.updReg (base + 1) (.word (BitVec.ofInt width value)) s1
    let t := AsmSem.updReg (base + 1) (BitVec.ofInt width value) t1
    have hctx : MemCtx p labs s t := by
      refine ⟨h.good, fun r => ?_, h.fp, h.mem, h.tfailed, h.be⟩
      simp only [s, t, LabSem.updReg, AsmSem.updReg]
      split
      · rfl
      · exact h.regs r
    have hs : asmInst (.mem .store (base + 1) (.addr base (BitVec.ofInt width offset))) s =
        LabSem.updReg (base + 1) (.word (BitVec.ofInt width value))
          (asmExt (.storeImm base offset value) s1) := by
      simp only [s, asmInst, LabSem.memOp, LabSem.memStore, asmExt, LabSem.storeValue, LabSem.addrValue,
        LabSem.updReg, hne, ↓reduceIte]
      cases s1.regs base <;> rfl
    have ht : instUpd (.mem .store (base + 1) (.addr base (BitVec.ofInt width offset))) t =
        AsmSem.updReg (base + 1) (BitVec.ofInt width value)
          (extUpd (.storeImm base offset value) t1) := by
      simp only [t, instUpd, AsmSem.memOp, AsmSem.memStore, extUpd, AsmSem.storeValue, writeMemWord_eq,
        addrHOL, readReg, AsmSem.updReg, hne, ↓reduceIte]
      rfl
    obtain ⟨h1, h2, -, -, h5⟩ := instSim_mem hctx .store (by simp) (base + 1)
      (.addr base (BitVec.ofInt width offset)) (by rw [hs]; exact hf)
    rw [ht] at h1 h2
    rw [hs, ht] at h5
    exact ⟨h1, h2, h5⟩

theorem incPc_decClock_asmExt_eq (instruction : AsmExt) (s : LabSem.State width C F)
    (hs : s.failed = false) (hf : ¬ (asmExt instruction s).failed) :
    incPc (decClock (asmExt instruction s)) =
      { s with memory := (asmExt instruction s).memory, pc := s.pc + 1, clock := s.clock - 1 } := by
  have hfail : (asmExt instruction s).failed = false := by simpa using hf
  cases instruction with
  | storeImm base offset value =>
    simp only [asmExt, LabSem.storeValue] at hfail ⊢
    split at hfail
    · simp [LabSem.assertState] at hfail
    · rename_i a ha
      simp only [LabSem.assertState, LabSem.updMem] at hfail
      simp only [incPc, decClock, LabSem.assertState, LabSem.updMem]
      rw [hfail, hs]

theorem updPc_extUpd_eq (instruction : AsmExt) (t : AsmState width) (pc : BitVec width)
    (ht : t.failed = false) (hf : ¬ (extUpd instruction t).failed) :
    AsmSem.updPc pc (extUpd instruction t) =
      { t with mem := (extUpd instruction t).mem, pc := pc } := by
  have hfail : (extUpd instruction t).failed = false := by simpa using hf
  cases instruction with
  | storeImm base offset value =>
    simp only [extUpd, AsmSem.storeValue, writeMemWord_eq, AsmSem.assertState] at hfail ⊢
    simp only [AsmSem.updPc]
    rw [hfail, ht]

end Flapjack.Compiler.Backend.LabToTarget
