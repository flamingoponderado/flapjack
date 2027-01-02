module

public import Flapjack.Compiler.Encoders.X64.Machine.AddrFormDecodeProof
public import Flapjack.Compiler.Encoders.X64.Machine.MemOperandCase

@[expose] public section

/-!
# The encoder cases of the 32-bit moves and `lea` with an index register

Flapjack extension, no HOL counterpart (`Compiler/Encoders/AsmMem.lean`).
-/

namespace Flapjack.Compiler.Encoders.X64

open Flapjack Compiler.Encoders.Asm Compiler.Encoders.AsmSem Compiler.Encoders.AsmProps

/-- The machine instruction of an operation. -/
def x64AddrOp : AddressOp → X64AddrOp
  | .load32 register => .load32 register
  | .store32 register => .store32 register
  | .lea register => .lea register

/-- The registers and the scale of an address that `asmOkExact` accepts. -/
def AddrOperandOk (op : X64AddrOp) : Option (Nat × Nat) → Prop
  | some (scale, index) => scale < 4 ∧ index < 16 ∧ index % 8 ≠ 4
  | none => ∃ register, op = .lea register

theorem decode_addr (op : X64AddrOp) (index : Option (Nat × Nat)) (base : Nat) (disp : BitVec 64)
    (hr : op.reg < 16) (hi : AddrOperandOk op index) (hb : base < 16)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    0 < (encodeInsn (.addr op index base disp)).length ∧
      decodeForm (byteListReader (encodeInsn (.addr op index base disp))) =
        some (.addr op index base disp, (encodeInsn (.addr op index base disp)).length) := by
  cases index with
  | none =>
    obtain ⟨register, rfl⟩ := hi
    refine ⟨?_, decode_lea_base register base hr hb disp hlo hhi⟩
    rw [encodeInsn_lea_base register base hr hb disp hlo hhi]
    simp
  | some pair =>
    obtain ⟨scale, index⟩ := pair
    obtain ⟨hs, hi, hi4⟩ := hi
    refine ⟨?_, decode_addr_indexed op scale index base hr hs hi hi4 hb disp hlo hhi⟩
    rw [encodeInsn_addr_indexed op scale index base hr hs hi hb disp hlo hhi]
    simp only [List.length_append, List.length_singleton]
    omega

/-- `lea`: one step that writes one register. -/
theorem case_leaSpine (r base : Nat) (off : BitVec 64) (i : HolAsm 64)
    (s1 s2 : AsmState 64) (ms : X64State) (insn : X64Insn)
    (hi : ∀ pc, asmUpd i pc s1 =
      updPc pc (instUpd (.arith (.binop .add r base (.imm off))) s1))
    (henc : x64Target.config.encode i = encodeInsn insn)
    (hdec : decode (fun k => ms.mem (ms.pc + BitVec.ofNat 64 k)) =
      some (insn, (encodeInsn insn).length))
    (hnext : x64Next ms = { writeReg ms r (readReg ms base + off) with
      pc := ms.pc + BitVec.ofNat 64 (encodeInsn insn).length })
    (htouch : ∀ a, a ∈ x64Touched ms insn → s1.memDomain a)
    (hrok : asmRegOkExact r x64Config = true) (hbok : asmRegOkExact base x64Config = true)
    (hpos : 0 < (encodeInsn insn).length)
    (h : asmStep x64Config s1 i s2 ∧ targetStateRel x64Target s1 ms) :
    CaseGoal i s1 s2 ms := by
  have st := x64Start _ s1 s2 ms h
  have hr : r < 16 := jumpReg_reg_lt r hrok
  have hregb := regOk_of_asmRegOk base hbok
  have hs2 : s2 = updPc (s1.pc + BitVec.ofNat 64 (encodeInsn insn).length)
      (updReg r (s1.regs base + off) s1) := by
    rw [← st.upd, hi, henc]
    rfl
  have hbm : bytesInMemoryHOL ms.pc (encodeInsn insn) ms.mem s1.memDomain := by
    have h' := st.bytesTarget
    rwa [henc, ← st.pc] at h'
  have hs2dom : s2.memDomain = s1.memDomain := by rw [hs2]; rfl
  have hq : targetStateRel x64Target s2 (x64Next ms) := by
    rw [hnext]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [x64Target_stateOk, x64StateOk, writeReg, st.failed, Bool.not_false]
    · rw [hs2]
      exact congrArg (· + _) st.pc
    · intro a ha
      rw [hs2]
      exact st.mem a (hs2dom ▸ ha)
    · intro x hx
      have hx16 : x < 16 := by simpa [x64Target_config, x64Config] using hx.1
      show readReg (writeReg ms r (readReg ms base + off)) x = s2.regs x
      rw [readReg_writeReg ms r _ x hr hx16, hs2, st.reg base hregb]
      simp only [updPc, updReg]
      by_cases hxr : x = r
      · rw [ite_eq_left hxr, ite_eq_left hxr]
      · rw [ite_eq_right hxr, ite_eq_right hxr]
        exact st.reg x hx
    · intro x hx
      rw [hs2]
      exact st.fp x (by simpa [x64Target_config, x64Config] using hx)
  let t : Nat → X64State := fun k => match k with | 0 => ms | _ => x64Next ms
  let offs : Nat → Nat := fun k => match k with | 0 => 0 | _ => (encodeInsn insn).length
  refine x64RunCase _ s1 s2 ms 0 t offs h (congrArg List.length henc) rfl ?_ ?_ ?_ ?_ hs2dom hq
  · intro k hk
    interval_cases k
    rfl
  · intro k h1 h2
    omega
  · intro k hk
    interval_cases k
    exact hpos
  · intro k hk
    interval_cases k
    exact ⟨_, _, hdec, bytesInMemoryHOL_domain _ _ _ _ hbm, htouch⟩

/-- The `address` constructor of `encoder_correct x64Target`. -/
theorem case_address (operation : AddressOp) (address : AsmAddress) (s1 s2 : AsmState 64)
    (ms : X64State)
    (h : asmStep x64Config s1 (.ext (.address operation address)) s2 ∧
      targetStateRel x64Target s1 ms) :
    CaseGoal (.ext (.address operation address)) s1 s2 ms := by
  have st := x64Start _ s1 s2 ms h
  have hok : asmOkExact (.ext (.address operation address)) x64Config = true := by
    simpa [x64Target_config] using st.asmOk
  obtain ⟨base, index, offset⟩ := address
  simp only [asmOkExact, asmExtOk, Bool.and_eq_true] at hok
  obtain ⟨-, ⟨⟨hrok, hbok⟩, hoff⟩, hidx⟩ := hok
  have hr : operation.register < 16 := jumpReg_reg_lt _ hrok
  have hb : base < 16 := jumpReg_reg_lt base hbok
  have hregb := regOk_of_asmRegOk base hbok
  obtain ⟨hlo, hhi⟩ := offsetBounds_of _ hoff
  have hreg : (x64AddrOp operation).reg = operation.register := by cases operation <;> rfl
  have hindex : AddrOperandOk (x64AddrOp operation) index ∧
      index.map (fun (scale, register) => (scale, totalNum2Zreg register)) = index ∧
      addrValue ms index base (BitVec.ofInt 64 offset) =
        readReg ms base + displacement ⟨base, index, offset⟩ s1 := by
    cases index with
    | none =>
      cases operation <;> simp at hidx
      exact ⟨⟨_, rfl⟩, rfl, rfl⟩
    | some pair =>
      obtain ⟨scale, index⟩ := pair
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hidx
      obtain ⟨⟨hiok, hs⟩, hi4⟩ := hidx
      have hi := jumpReg_reg_lt index hiok
      refine ⟨⟨hs, hi, hi4⟩, ?_, ?_⟩
      · simp only [Option.map_some, totalNum2Zreg_eq index hi]
      · simp only [addrValue, displacement, AsmSem.readReg,
          st.reg index (regOk_of_asmRegOk index hiok), BitVec.add_assoc]
  obtain ⟨hiok, hmap, haddr⟩ := hindex
  obtain ⟨hpos, hdform⟩ := decode_addr (x64AddrOp operation) index base _ (hreg ▸ hr) hiok hb hlo hhi
  have henc : x64Target.config.encode (.ext (.address operation ⟨base, index, offset⟩)) =
      encodeInsn (.addr (x64AddrOp operation) index base (BitVec.ofInt 64 offset)) := by
    rw [x64Target_config, x64Config_encode]
    refine x64Enc_of_flatMap _ _ ?_ (List.length_pos_iff.mp hpos)
    cases operation <;>
      simp only [AddressOp.register] at hr <;>
      simp only [x64Ast, x64AddrOp, totalNum2Zreg_eq _ hb, totalNum2Zreg_eq _ hr, hmap,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hbm : bytesInMemoryHOL ms.pc
      (encodeInsn (.addr (x64AddrOp operation) index base (BitVec.ofInt 64 offset))) ms.mem
      s1.memDomain := by
    have h' := st.bytesTarget
    rwa [henc, ← st.pc] at h'
  have hdec := decode_bytesInMemory _ _ ms.mem s1.memDomain _ _ hbm hdform rfl
  have hupd : ∀ pc, asmUpd (.ext (.address operation ⟨base, index, offset⟩)) pc s1 =
      updPc pc (instUpd (operation.inst base (displacement ⟨base, index, offset⟩ s1)) s1) :=
    fun _ => rfl
  have hnext : x64Next ms = { execAddrOp (x64AddrOp operation)
        (readReg ms base + displacement ⟨base, index, offset⟩ s1) ms with
      pc := ms.pc + BitVec.ofNat 64
        (encodeInsn (.addr (x64AddrOp operation) index base (BitVec.ofInt 64 offset))).length } := by
    rw [← haddr]
    simp only [x64Next, st.failed, Bool.false_eq_true, ite_false, hdec, execInsn]
  have htouched : x64Touched ms (.addr (x64AddrOp operation) index base (BitVec.ofInt 64 offset)) =
      bytesAt (readReg ms base + displacement ⟨base, index, offset⟩ s1)
        (x64AddrOp operation).size := by
    rw [← haddr]; rfl
  generalize displacement ⟨base, index, offset⟩ s1 = d at hupd hnext htouched
  cases operation with
  | lea r =>
    refine case_leaSpine r base d _ s1 s2 ms _ hupd henc hdec hnext ?_ hrok hbok hpos h
    intro a ha
    rw [htouched] at ha
    simp [x64AddrOp, X64AddrOp.size, bytesAt] at ha
  | load32 r =>
    have hspec : LoadForm .load32 r base d 2 := loadForm_of_memLoad rfl
    have hdom := memLoadDomain .load32 r base d _ s1 s2 2 hspec hupd st.upd st.be st.ok
    refine case_memLoadSpine .load32 r base d _ s1 s2 ms 2 (by decide) _ hspec hupd henc hdec ?_ ?_
      hdom hrok hbok hpos h
    · rw [hnext]
      simp only [x64AddrOp, execAddrOp]
      rw [writeRegSized_z32_eq ms r _ (readMemN_four_lt ms _)]
      rfl
    · rw [htouched, st.reg base hregb]
      exact bytesAt_subset hdom
  | store32 r =>
    have hspec : memOp (width := 64) .store32 = memStore (width := 64) (2 ^ 2) := rfl
    have hdom := memStoreDomain .store32 r base d _ s1 s2 2 hspec hupd st.upd st.be st.ok
    refine case_memStoreSpine .store32 r base d _ s1 s2 ms 2 (by decide) _ hspec hupd henc hdec
      hnext ?_ hrok hbok hpos h
    rw [htouched, st.reg base hregb]
    exact bytesAt_subset hdom

end Flapjack.Compiler.Encoders.X64
