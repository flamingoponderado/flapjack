module

public import Flapjack.Compiler.Backend.LabSem.MemOperand

@[expose] public section

/-!
# What the instructions with an operand in memory depend on
-/

namespace Flapjack.Compiler.Backend.LabSem

open Flapjack.Compiler.Encoders.Asm

variable {width : Nat} [NeZero width] {C F : Type}

theorem loadValue_load (base : Nat) (offset : Int)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    loadValue .load base offset s =
      match addrValue (.addr base (BitVec.ofInt width offset)) s with
      | none => none
      | some a =>
          if s.failed || !(decide (a.toNat % (width / 8) = 0) && s.memDomain a) then none
          else some (s.memory a) := by
  cases ha : addrValue (.addr base (BitVec.ofInt width offset)) s with
  | none => simp [loadValue, asmInst, memOp, memLoad, ha, assertState]
  | some a => simp [loadValue, asmInst, memOp, memLoad, ha, assertState, updReg, or_comm]

theorem loadValue_load8 (base : Nat) (offset : Int)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    loadValue .load8 base offset s =
      match addrValue (.addr base (BitVec.ofInt width offset)) s with
      | none => none
      | some a =>
          match memLoadByteAuxExact s.memory s.memDomain s.be a with
          | none => none
          | some byte => if s.failed then none else some (.word (byte.setWidth width)) := by
  cases ha : addrValue (.addr base (BitVec.ofInt width offset)) s with
  | none => simp [loadValue, asmInst, memOp, memLoadByte, ha, assertState]
  | some a =>
    cases hb : memLoadByteAuxExact s.memory s.memDomain s.be a with
    | none => simp [loadValue, asmInst, memOp, memLoadByte, ha, hb, assertState]
    | some byte => simp [loadValue, asmInst, memOp, memLoadByte, ha, hb, updReg]

/-- The registers of a comparison with memory. -/
def memCompareReads : MemCompare → List Nat
  | .byteImm base _ _ => [base]
  | .memReg base _ register => [base, register]
  | .regMem register base _ => [register, base]

theorem memCompare_congr (comparison : HolCmp) (operands : MemCompare)
    (s t : Flapjack.Compiler.Backend.LabSem.State width C F)
    (hregs : ∀ r ∈ memCompareReads operands, s.regs r = t.regs r)
    (hmem : s.memory = t.memory) (hdom : s.memDomain = t.memDomain) (hbe : s.be = t.be)
    (hfailed : s.failed = t.failed) :
    memCompare comparison operands s = memCompare comparison operands t := by
  cases operands <;>
    simp only [memCompareReads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hregs <;>
    simp only [memCompare, loadValue_load, loadValue_load8, addrValue, hregs, hmem, hdom, hbe,
      hfailed]

/-- An instruction with other values of the fields that it does not use. -/
theorem asmInst_reframe (instruction : HolInst width)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) (pc : Nat) (code : LabProgHOL width)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) :
    asmInst instruction { s with
        pc := pc, code := code, compile := compile, compileOracle := oracle, clock := clock } =
      { asmInst instruction s with
        pc := pc, code := code, compile := compile, compileOracle := oracle, clock := clock } := by
  cases instruction with
  | skip => rfl
  | const => rfl
  | arith operation =>
    cases operation <;> simp only [asmInst, arithUpd, regImm]
    all_goals repeat' first
      | rfl
      | simp_all [binopUpd, updReg, assertState]
      | split
  | mem operator register address =>
    cases operator <;> simp only [asmInst, memOp, memLoad, memStore,
      memLoad32, memStore32, memLoadByte, memStoreByte, memLoadU, addrValue]
    all_goals repeat' first
      | rfl
      | simp_all [updReg, updMem, assertState]
      | split
  | fp operation =>
    cases operation <;> simp only [asmInst, fpUpd, readFpReg]
    all_goals repeat' first
      | rfl
      | simp_all [updFpReg, updReg, assertState]
      | split

/-- `asmExt` with other values of the fields that it does not use. -/
theorem asmExt_reframe (instruction : AsmExt)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) (pc : Nat) (code : LabProgHOL width)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) :
    asmExt instruction { s with
        pc := pc, code := code, compile := compile, compileOracle := oracle, clock := clock } =
      { asmExt instruction s with
        pc := pc, code := code, compile := compile, compileOracle := oracle, clock := clock } := by
  cases instruction with
  | storeImm =>
    simp only [asmExt, storeValue, addrValue]
    repeat' first
      | rfl
      | split
  | address operation address =>
    simp only [asmExt, asmAddress]
    have h : displacement address { s with pc := pc, code := code, compile := compile
                                           compileOracle := oracle, clock := clock } =
        displacement address s := rfl
    rw [h]
    cases displacement address s with
    | none => rfl
    | some value => exact asmInst_reframe _ s pc code compile oracle clock

theorem memCompare_withClock (comparison : HolCmp) (operands : MemCompare)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) (clock : Nat) :
    memCompare comparison operands { s with clock := clock } = memCompare comparison operands s :=
  memCompare_congr _ _ _ _ (fun _ _ => rfl) rfl rfl rfl rfl

end Flapjack.Compiler.Backend.LabSem
