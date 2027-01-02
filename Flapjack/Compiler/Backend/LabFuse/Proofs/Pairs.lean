module

public import Flapjack.Compiler.Backend.LabFuse.Proofs.Places

@[expose] public section

/-!
# One instruction does what the two instructions did
-/

namespace Flapjack.Compiler.Backend.LabFuse

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Encoders.Asm Flapjack

variable {width : Nat} [NeZero width] {C F : Type}

/-- The registers after a write. -/
def setReg (register : Nat) (value : WordLocW width) (r : Nat → WordLocW width) :
    Nat → WordLocW width := fun x => if x = register then value else r x

theorem load_cases {operator : HolMemop} (hop : operator = .load ∨ operator = .load8)
    (loaded base : Nat) (offset : BitVec width) (t : LabSem.State width C F) :
    ((asmInst (.mem operator loaded (.addr base offset)) t).failed = true ∧
      loadValue operator base offset.toInt t = none) ∨
    ∃ value, asmInst (.mem operator loaded (.addr base offset)) t = updReg loaded value t ∧
      t.failed = false ∧ loadValue operator base offset.toInt t = some value := by
  rcases hop with rfl | rfl
  · rw [loadValue_load, BitVec.ofInt_toInt]
    simp only [asmInst, memOp, memLoad]
    cases addrValue (.addr base offset) t with
    | none => exact .inl ⟨rfl, rfl⟩
    | some a =>
      simp only
      cases hd : decide (a.toNat % (width / 8) = 0) && t.memDomain a with
      | false => exact .inl ⟨rfl, by simp⟩
      | true =>
        cases hf : t.failed with
        | true => exact .inl ⟨by simp [assertState, updReg, hf], by simp⟩
        | false => exact .inr ⟨_, rfl, rfl, by simp⟩
  · rw [loadValue_load8, BitVec.ofInt_toInt]
    simp only [asmInst, memOp, memLoadByte]
    cases addrValue (.addr base offset) t with
    | none => exact .inl ⟨rfl, rfl⟩
    | some a =>
      simp only
      cases memLoadByteAuxExact t.memory t.memDomain t.be a with
      | none => exact .inl ⟨rfl, rfl⟩
      | some byte =>
        cases hf : t.failed with
        | true => exact .inl ⟨by simp [updReg, hf], by simp⟩
        | false => exact .inr ⟨_, rfl, rfl, by simp⟩

theorem loadValue_withRegs {operator : HolMemop} (hop : operator = .load ∨ operator = .load8)
    {base : Nat} (offset : Int) (t : LabSem.State width C F) {r' : Nat → WordLocW width}
    (h : t.regs base = r' base) :
    loadValue operator base offset (withRegs r' t) = loadValue operator base offset t := by
  have ha : addrValue (.addr base (BitVec.ofInt width offset)) (withRegs r' t) =
      addrValue (.addr base (BitVec.ofInt width offset)) t := by
    simp only [addrValue, withRegs, h]
  rcases hop with rfl | rfl
  · rw [loadValue_load, loadValue_load, ha]; rfl
  · rw [loadValue_load8, loadValue_load8, ha]; rfl

theorem loadValue_byte {base : Nat} {offset : Int} {t : LabSem.State width C F}
    {value : WordLocW width} (h : loadValue .load8 base offset t = some value) :
    ∃ byte : BitVec 8, value = .word (byte.setWidth width) := by
  rw [loadValue_load8] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · exact ⟨_, (Option.some.inj h).symm⟩

/-- Both sides are less than 256, so the sign does not matter. -/
theorem byteCompare_same (hw : 9 ≤ width) (comparison : HolCmp) (left right : BitVec width)
    (h1 : left.toNat < 256) (h2 : right.toNat < 256) :
    wordCmpHOL (byteCompare comparison) left right = wordCmpHOL comparison left right := by
  have hp : 256 ≤ 2 ^ (width - 1) := Nat.pow_le_pow_right (n := 2) (by omega) (show 8 ≤ width - 1 by omega)
  have hless : holAsmSignedLess left right = decide (left < right) := by
    unfold holAsmSignedLess
    simp only [show left.toNat < 2 ^ (width - 1) by omega, show right.toNat < 2 ^ (width - 1) by omega,
      ↓reduceIte, BitVec.lt_def]
  cases comparison <;> simp only [byteCompare, wordCmpHOL, hless]

theorem memOperands_same (hw : 9 ≤ width) {config : AsmConfigExact width} {operator : HolMemop}
    {loaded base : Nat} {offset : BitVec width} {comparison comparison' : HolCmp} {register : Nat}
    {operand : HolRegImm width} {operands : MemCompare} {dead : Dead}
    (hm : memOperands operator loaded base offset comparison register operand =
      some (comparison', operands))
    (hok : asmMemCompareOk comparison' operands config = true) (t : LabSem.State width C F)
    {r' : Nat → WordLocW width}
    (hs : SameBut (instDead (.mem operator loaded (.addr base offset))
      ((dead.read register).readOperand operand)) t.regs r') :
    ((asmInst (.mem operator loaded (.addr base offset)) t).failed = true ∧
      memCompare comparison' operands (withRegs r' t) = none) ∨
    ∃ value, asmInst (.mem operator loaded (.addr base offset)) t = updReg loaded value t ∧
      t.failed = false ∧ memCompare comparison' operands (withRegs r' t) =
        wordSemWordCmp comparison (setReg loaded value t.regs register)
          (regImm operand (updReg loaded value t)) := by
  unfold memOperands at hm
  split at hm
  · -- a byte and a number
    rename_i number
    split at hm
    · rename_i hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      have hbase := (SameBut.read hs).2
      have hl := loadValue_withRegs (.inr rfl) offset.toInt t hbase
      have hlt : number.toNat < 256 := by
        simp only [asmMemCompareOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.1.2
      rcases load_cases (.inr rfl) loaded base offset t with ⟨h1, h2⟩ | ⟨value, h1, h2, h3⟩
      · exact .inl ⟨h1, by simp only [memCompare, hl, h2]⟩
      · refine .inr ⟨value, h1, h2, ?_⟩
        obtain ⟨byte, rfl⟩ := loadValue_byte h3
        simp only [memCompare, hl, h3, setReg, hr, ↓reduceIte, regImm, wordSemWordCmp,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [byteCompare_same hw _ _ _ ?_ hlt]
        have := byte.isLt
        rw [BitVec.toNat_setWidth]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · simp at hm
  · -- a word and a register
    rename_i right
    have hs1 := SameBut.read hs
    have hs2 := (SameBut.write hs1.1 (.word 0))
    have hbase := hs1.2
    have hl := loadValue_withRegs (.inl rfl) offset.toInt t hbase
    have hright : right ≠ loaded → t.regs right = r' right := fun hne => by
      have := (SameBut.read hs2).2
      simpa only [hne, ↓reduceIte] using this
    have hleft : register ≠ loaded → t.regs register = r' register := fun hne => by
      have := (SameBut.read (SameBut.read hs2).1).2
      simpa only [hne, ↓reduceIte] using this
    split at hm
    · rename_i hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      have hv : (withRegs r' t).regs right = t.regs right := (hright hr.2).symm
      rcases load_cases (.inl rfl) loaded base offset t with ⟨h1, h2⟩ | ⟨value, h1, h2, h3⟩
      · exact .inl ⟨h1, by simp only [memCompare, hl, h2]⟩
      · refine .inr ⟨value, h1, h2, ?_⟩
        simp only [memCompare, hl, h3, setReg, hr, ↓reduceIte, regImm, updReg, hv, ne_eq,
          not_false_eq_true]
    · split at hm
      · rename_i hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
        have hv : (withRegs r' t).regs register = t.regs register := (hleft hr.2).symm
        rcases load_cases (.inl rfl) loaded base offset t with ⟨h1, h2⟩ | ⟨value, h1, h2, h3⟩
        · exact .inl ⟨h1, by simp only [memCompare, hl, h2]⟩
        · refine .inr ⟨value, h1, h2, ?_⟩
          simp only [memCompare, hl, h3, setReg, hr, ↓reduceIte, regImm, updReg, hv]
      · simp at hm
  · simp at hm

/-- A constant that goes to memory only. -/
theorem storeImm_same {loaded base : Nat} {value offset : BitVec width} (hne : base ≠ loaded)
    (t : LabSem.State width C F) {r' : Nat → WordLocW width} (hbase : t.regs base = r' base) :
    asmInst (.mem .store loaded (.addr base offset)) (updReg loaded (.word value) t) =
        withRegs (setReg loaded (.word value) t.regs)
          (asmExt (.storeImm base offset.toInt value.toInt) t) ∧
      asmExt (.storeImm base offset.toInt value.toInt) (withRegs r' t) =
        withRegs r' (asmExt (.storeImm base offset.toInt value.toInt) t) := by
  have ha : addrValue (.addr base offset) (updReg loaded (.word value) t) =
      addrValue (.addr base offset) t := by
    simp only [addrValue, updReg, hne, ↓reduceIte]
  have hb : addrValue (.addr base offset) (withRegs r' t) = addrValue (.addr base offset) t := by
    simp only [addrValue, withRegs, hbase]
  simp only [asmInst, memOp, memStore, asmExt, storeValue, BitVec.ofInt_toInt, ha, hb]
  cases addrValue (.addr base offset) t with
  | none => exact ⟨rfl, rfl⟩
  | some a =>
    refine ⟨?_, rfl⟩
    simp only [updReg, ↓reduceIte, withRegs, updMem, assertState]
    rfl

end Flapjack.Compiler.Backend.LabFuse
