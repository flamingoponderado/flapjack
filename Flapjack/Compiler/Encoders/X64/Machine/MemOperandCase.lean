module

public import Flapjack.Compiler.Encoders.AsmProps.AsmConsts
public import Flapjack.Compiler.Encoders.X64.Machine.JumpCmpCase
public import Flapjack.Compiler.Encoders.X64.Machine.MemCase
public import Flapjack.Compiler.Encoders.X64.Machine.MemFormDecodeProof

@[expose] public section

/-!
# The cases of `encoder_correct x64Target` for operands in memory

`jumpCmpMem` lowers to one comparison with memory and a long conditional jump, `storeImm` to
one `mov` of an immediate. CakeML does not have these instructions
(`docs/TURBO-OPTIMIZATIONS.md` item 19).
-/

namespace Flapjack.Compiler.Encoders.X64

open Flapjack Compiler.Encoders.Asm Compiler.Encoders.AsmSem Compiler.Encoders.AsmProps

/-! ## What `asm_ok` says -/

/-- The jump of a comparison with memory has a displacement of 32 bits: the two instructions
have at most 15 bytes. -/
theorem cjump_offset_sub_length (w : BitVec 64) (n : Nat) (h6 : 6 ≤ n) (h15 : n ≤ 15)
    (h1 : asmCjumpOffsetOkExact x64Config w = true)
    (h2 : asmCjumpOffsetOkExact x64Config (w - 2) = true) :
    -(2^31 : Int) ≤ (w - BitVec.ofNat 64 n).toInt ∧ (w - BitVec.ofNat 64 n).toInt < 2^31 := by
  obtain ⟨hlo, hhi⟩ := cjump_offset_range w h1
  obtain ⟨hlo2, -⟩ := cjump_offset_range (w - 2) h2
  have hmin : (x64Min32 + 13 : BitVec 64).toInt = -(2^31 : Int) + 13 := by decide
  have hmax : (x64Max32 + 5 : BitVec 64).toInt = (2^31 : Int) - 1 + 5 := by decide
  rw [hmin] at hlo hlo2
  rw [hmax] at hhi
  have sub : ∀ v : BitVec 64, v.toInt = 2 ∨ (6 ≤ v.toInt ∧ v.toInt ≤ 15) →
      (w - v).toInt = w.toInt - v.toInt := by
    intro v hv
    rw [BitVec.toInt_sub, Int.bmod_def]
    norm_num
    omega
  have hn : (BitVec.ofNat 64 n).toInt = n := by interval_cases n <;> decide
  have e2 := sub 2 (Or.inl (by decide))
  have en := sub (BitVec.ofNat 64 n) (Or.inr (by rw [hn]; omega))
  have h22 : ((2 : BitVec 64).toInt : Int) = 2 := by decide
  rw [h22] at e2
  rw [en, hn]
  omega

theorem memTail_length_le (reg base : Nat) (disp : BitVec 64) :
    1 ≤ (memTail reg base disp).length ∧ (memTail reg base disp).length ≤ 6 := by
  rw [memTail_length]
  split_ifs <;> omega

/-! ## The value of the load -/

/-- A successful `loadValue` read the bytes at the address, all of them in the domain. -/
theorem loadValue_bytes {operator : HolMemop} {base : Nat} {offset : Int} {size : Nat}
    (hspec : LoadForm operator base base (BitVec.ofInt 64 offset) size) (hsize : size < 4)
    {s : AsmState 64} {ms : X64State} (hbe : s.be = false)
    (hmem : ∀ a, s.memDomain a → ms.mem a = s.mem a) (hreg : readReg ms base = s.regs base)
    (hok : (loadValue operator base offset s).2.failed = false) :
    (loadValue operator base offset s).1 =
        readMemN ms (2 ^ size) (readReg ms base + BitVec.ofInt 64 offset) ∧
      ∀ a ∈ bytesAt (readReg ms base + BitVec.ofInt 64 offset) (2 ^ size), s.memDomain a := by
  obtain ⟨g, hg⟩ := hspec s hbe
  have hv : (loadValue operator base offset s).1 = (readMemWord (resultWidth := 64)
      (s.regs base + BitVec.ofInt 64 offset) (2 ^ size) s).1 := by
    simp only [loadValue, hg, AsmSem.readReg, assertState, updReg, ite_true]
  have hf : (readMemWord (resultWidth := 64)
      (s.regs base + BitVec.ofInt 64 offset) (2 ^ size) s).2.failed = false := by
    simp only [loadValue, hg, assertState, updReg] at hok
    exact ((Bool.or_eq_false_iff).1 hok).2
  have hdom := readMemWord_domain _ _ s hbe hf
  rw [hv, hreg]
  exact ⟨readValue_agree _ size hsize s ms hbe hdom hmem, bytesAt_subset hdom⟩

/-! ## The comparison -/

/-- The number of a byte comparison as `x64MemCompare` writes it. -/
def byteNumber (value : Nat) : BitVec 64 :=
  if value < 128 then BitVec.ofNat 64 value else BitVec.ofNat 64 value - 256

theorem byteNumber_range (value : Nat) (h : value < 256) :
    (-128 ≤ (byteNumber value).toInt ∧ (byteNumber value).toInt ≤ 127) ∧
      (byteNumber value).setWidth 8 = BitVec.ofNat 8 value := by
  unfold byteNumber
  interval_cases value <;> decide

/-- The flags of a comparison of bytes give the comparison of the zero-extended bytes, if it is
unsigned. -/
theorem evalCond_subFlags8 (operator : Cmp) (a : BitVec 8) (value : Nat) (h : value < 256)
    (hop : (operator == .equal || operator == .lower || operator == .notEqual ||
      operator == .notLower) = true) :
    evalCond (x64Cmp operator) (subFlags8 a (BitVec.ofNat 8 value)) =
      wordCmpHOL operator (a.setWidth 64) (BitVec.ofNat 64 value) := by
  have ha := a.isLt
  have hn : (BitVec.ofNat 8 value).toNat = value := by
    rw [BitVec.toNat_ofNat]; omega
  have hw : (a.setWidth 64).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]; omega
  have hv : (BitVec.ofNat 64 value).toNat = value := by
    rw [BitVec.toNat_ofNat]; omega
  have hz : (subFlags8 a (BitVec.ofNat 8 value)).zf =
      (a.setWidth 64 == BitVec.ofNat 64 value) := by
    simp only [subFlags8, _root_.beq_eq_decide]
    apply decide_eq_decide.mpr
    have h0 : (a - BitVec.ofNat 8 value = 0) ↔ a = BitVec.ofNat 8 value := by
      rw [BitVec.sub_eq_iff_eq_add]; simp
    rw [h0, ← BitVec.toNat_inj, ← BitVec.toNat_inj, hn, hw, hv]
  have hc : (subFlags8 a (BitVec.ofNat 8 value)).cf =
      decide (a.setWidth 64 < BitVec.ofNat 64 value) := by
    simp only [subFlags8, BitVec.lt_def, hn, hw, hv]
  cases operator <;> first
    | exact absurd hop (by decide)
    | simp only [x64Cmp, evalCond, wordCmpHOL, hz, hc]
  all_goals simp [bne]

/-- What the first instruction of `jumpCmpMem` does, from a state that agrees with the source. -/
structure CompareStep (operator : Cmp) (operands : MemCompare) (s1 : AsmState 64)
    (ms : X64State) : Prop where
  decoded : decodeForm (byteListReader (encodeInsn (x64MemCompare operands))) =
    some (x64MemCompare operands, (encodeInsn (x64MemCompare operands)).length)
  short : 0 < (encodeInsn (x64MemCompare operands)).length ∧
    (encodeInsn (x64MemCompare operands)).length ≤ 9
  touched : ∀ a ∈ x64Touched ms (x64MemCompare operands), s1.memDomain a
  next : ∃ flags, (∀ len, decode (fun k => ms.mem (ms.pc + BitVec.ofNat 64 k)) =
      some (x64MemCompare operands, len) →
        x64Next ms = { ms with flags := flags, pc := ms.pc + BitVec.ofNat 64 len }) ∧
    evalCond (x64Cmp operator) flags = wordCmpHOL operator (memCompareValues operands s1).1.1
      (memCompareValues operands s1).1.2

theorem compareStep (operator : Cmp) (operands : MemCompare) (s1 : AsmState 64) (ms : X64State)
    (hok : asmMemCompareOk operator operands x64Config = true) (hbe : s1.be = false)
    (hfailed : ms.failed = false)
    (hmem : ∀ a, s1.memDomain a → ms.mem a = s1.mem a)
    (hreg : ∀ r, r < x64Target.config.regCount ∧
      x64Target.config.avoidRegs.contains r = false → readReg ms r = s1.regs r)
    (hnf : (memCompareValues operands s1).2.failed = false) :
    CompareStep operator operands s1 ms := by
  have noTest : (!(operator == .test || operator == .notTest)) = true →
      isTest operator = false := by
    cases operator <;> decide
  cases operands with
  | byteImm base offset value =>
    simp only [asmMemCompareOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hb, hoff⟩, hv⟩, hop⟩ := hok
    have hb16 := jumpReg_reg_lt base hb
    have hbr := hreg base (regOk_of_asmRegOk base hb)
    obtain ⟨hlo, hhi⟩ := offsetBounds_of _ hoff
    obtain ⟨hi8, hi⟩ := byteNumber_range value hv
    have hx : x64MemCompare (.byteImm base offset value) =
        .cmpMI8 base (BitVec.ofInt 64 offset) (byteNumber value) := by
      simp only [x64MemCompare, totalNum2Zreg_eq base hb16, byteNumber]
    obtain ⟨hval, hdom⟩ := loadValue_bytes (operator := .load8) (size := 0)
      (loadForm_of_memLoad rfl) (by decide) hbe hmem hbr hnf
    rw [pow_zero, readMemN_one, readBytes_one] at hval
    have hl := memTail_length_le 7 base (BitVec.ofInt 64 offset)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx]; exact decode_cmpMI8 base _ _ hb16 hlo hhi hi8
    · rw [hx, encodeInsn_cmpMI8 base _ _ hb16 hlo hhi hi8]
      simp only [List.length_append, List.length_cons, List.length_nil]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    · rw [hx]; exact hdom
    · refine ⟨subFlags8 (ms.mem (readReg ms base + BitVec.ofInt 64 offset))
        ((byteNumber value).setWidth 8), ?_, ?_⟩
      · intro len hdec
        rw [hx] at hdec
        simp only [x64Next, hfailed, Bool.false_eq_true, ite_false, hdec, execInsn]
      · rw [hi, evalCond_subFlags8 operator _ value hv hop]
        show _ = wordCmpHOL operator (loadValue .load8 base offset s1).1 (BitVec.ofNat 64 value)
        rw [hval]
  | memReg base offset register =>
    simp only [asmMemCompareOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hb, hr⟩, hoff⟩, hop⟩ := hok
    have hb16 := jumpReg_reg_lt base hb
    have hr16 := jumpReg_reg_lt register hr
    have hbr := hreg base (regOk_of_asmRegOk base hb)
    have hrr := hreg register (regOk_of_asmRegOk register hr)
    obtain ⟨hlo, hhi⟩ := offsetBounds_of _ hoff
    have hx : x64MemCompare (.memReg base offset register) =
        .cmpMR64 base (BitVec.ofInt 64 offset) register := by
      simp only [x64MemCompare, totalNum2Zreg_eq base hb16, totalNum2Zreg_eq register hr16]
    obtain ⟨hval, hdom⟩ := loadValue_bytes (operator := .load) (size := 3)
      (loadForm_of_memLoad rfl) (by decide) hbe hmem hbr hnf
    have hl := memTail_length_le register base (BitVec.ofInt 64 offset)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx]; exact decode_cmpMR64 base _ register hr16 hb16 hlo hhi
    · rw [hx, encodeInsn_cmpMR64 base _ register hr16 hb16 hlo hhi]
      generalize memTail register base (BitVec.ofInt 64 offset) = tail at hl ⊢
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hx]; exact hdom
    · refine ⟨subFlags (readMemN ms 8 (readReg ms base + BitVec.ofInt 64 offset))
        (readReg ms register), ?_, ?_⟩
      · intro len hdec
        rw [hx] at hdec
        simp only [x64Next, hfailed, Bool.false_eq_true, ite_false, hdec, execInsn]
      · rw [evalCond_x64Cmp operator (noTest hop), hrr]
        show _ = wordCmpHOL operator (loadValue .load base offset s1).1 (s1.regs register)
        rw [hval]
        rfl
  | regMem register base offset =>
    simp only [asmMemCompareOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hb, hr⟩, hoff⟩, hop⟩ := hok
    have hb16 := jumpReg_reg_lt base hb
    have hr16 := jumpReg_reg_lt register hr
    have hbr := hreg base (regOk_of_asmRegOk base hb)
    have hrr := hreg register (regOk_of_asmRegOk register hr)
    obtain ⟨hlo, hhi⟩ := offsetBounds_of _ hoff
    have hx : x64MemCompare (.regMem register base offset) =
        .cmpRM64 register base (BitVec.ofInt 64 offset) := by
      simp only [x64MemCompare, totalNum2Zreg_eq base hb16, totalNum2Zreg_eq register hr16]
    obtain ⟨hval, hdom⟩ := loadValue_bytes (operator := .load) (size := 3)
      (loadForm_of_memLoad rfl) (by decide) hbe hmem hbr hnf
    have hl := memTail_length_le register base (BitVec.ofInt 64 offset)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx]; exact decode_cmpRM64 register base hr16 hb16 _ hlo hhi
    · rw [hx, encodeInsn_cmpRM64 register base hr16 hb16 _ hlo hhi]
      generalize memTail register base (BitVec.ofInt 64 offset) = tail at hl ⊢
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hx]; exact hdom
    · refine ⟨subFlags (readReg ms register)
        (readMemN ms 8 (readReg ms base + BitVec.ofInt 64 offset)), ?_, ?_⟩
      · intro len hdec
        rw [hx] at hdec
        simp only [x64Next, hfailed, Bool.false_eq_true, ite_false, hdec, execInsn]
      · rw [evalCond_x64Cmp operator (noTest hop), hrr]
        show _ = wordCmpHOL operator (s1.regs register) (loadValue .load base offset s1).1
        rw [hval]
        rfl

/-- The `jumpCmpMem` constructor of `encoder_correct x64Target`. -/
theorem case_jumpCmpMem (operator : Cmp) (operands : MemCompare) (target : BitVec 64)
    (s1 s2 : AsmState 64) (ms : X64State)
    (h : asmStep x64Config s1 (.jumpCmpMem operator operands target) s2 ∧
      targetStateRel x64Target s1 ms) :
    CaseGoal (.jumpCmpMem operator operands target) s1 s2 ms := by
  have st := x64Start _ s1 s2 ms h
  have hok : asmOkExact (.jumpCmpMem operator operands target) x64Config = true := by
    simpa [x64Target_config] using st.asmOk
  simp only [asmOkExact, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨-, hco⟩, hco2⟩, hcmp⟩ := hok
  -- the source state after the instruction
  have hnext2 : (memCompareValues operands s1).2 =
      { s1 with failed := (memCompareValues operands s1).2.failed } :=
    memCompareValues_state operands s1
  have hupd : ∀ pc, asmUpd (.jumpCmpMem operator operands target) pc s1 =
      if wordCmpHOL operator (memCompareValues operands s1).1.1
        (memCompareValues operands s1).1.2
      then jumpToOffset target { s1 with failed := (memCompareValues operands s1).2.failed }
      else updPc pc { s1 with failed := (memCompareValues operands s1).2.failed } := by
    intro pc
    rw [← hnext2]
    rfl
  have hs2 := st.upd
  rw [hupd] at hs2
  have hnf : (memCompareValues operands s1).2.failed = false := by
    have hf := st.ok
    rw [← hs2] at hf
    split at hf <;> simpa [jumpToOffset, updPc] using hf
  have hc := compareStep operator operands s1 ms hcmp st.be st.failed st.mem st.reg hnf
  obtain ⟨flags, hstep, hflags⟩ := hc.next
  rw [hnf] at hs2
  clear hupd
  generalize wordCmpHOL operator (memCompareValues operands s1).1.1
    (memCompareValues operands s1).1.2 = taken at hflags hs2
  -- the two instructions
  generalize hinsn : x64MemCompare operands = insn at hc hstep
  generalize hlen : (encodeInsn insn).length = len at *
  have hshort : 0 < len ∧ len ≤ 9 := by
    have := hc.short
    rwa [hinsn, hlen] at this
  have hdecoded : decodeForm (byteListReader (encodeInsn insn)) = some (insn, len) := by
    have := hc.decoded
    rwa [hinsn, hlen] at this
  have htouched : ∀ a ∈ x64Touched ms insn, s1.memDomain a := by
    have := hc.touched
    rwa [hinsn] at this
  have hr := cjump_offset_sub_length target (len + 6) (by omega) (by omega) hco hco2
  have hjcc := encodeInsn_jcc_long (x64Cmp operator) (target - BitVec.ofNat 64 (len + 6))
    (x64Cmp_ne_zP operator) (x64Cmp_ne_zAlways operator) hr.1 hr.2
  have henc : x64Target.config.encode (.jumpCmpMem operator operands target) =
      encodeInsn insn ++ encodeInsn (.jcc (x64Cmp operator)
        (target - BitVec.ofNat 64 (len + 6))) := by
    rw [x64Target_config, x64Config_encode]
    refine x64Enc_of_flatMap _ _ ?_ ?_
    · simp only [x64Ast, hinsn, hlen, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · intro h'
      have := congrArg List.length h'
      rw [List.length_append, hlen, hjcc] at this
      simp at this
  have hlen2 : (x64Target.config.encode (.jumpCmpMem operator operands target)).length =
      len + 6 := by
    rw [henc, List.length_append, hlen, hjcc]
  rw [hlen2] at hs2
  have hbm : bytesInMemoryHOL ms.pc (encodeInsn insn ++ encodeInsn (.jcc (x64Cmp operator)
      (target - BitVec.ofNat 64 (len + 6)))) ms.mem s1.memDomain := by
    have h' := st.bytesTarget
    rwa [henc, ← st.pc] at h'
  obtain ⟨hb0, hb1⟩ := (bytesInMemory_append _ _ ms.pc ms.mem s1.memDomain).1 hbm
  rw [hlen] at hb1
  have hdec0 := decode_bytesInMemory _ _ ms.mem s1.memDomain _ _ hb0 hdecoded (by omega)
    (hi := by rw [← hinsn]; cases operands <;> rfl)
  have hdec1 := decode_bytesInMemory _ _ ms.mem s1.memDomain _ _ hb1
    (decode_jcc_long_other (x64Cmp operator) (x64Cmp_ne_zAlways operator)
      (x64Cmp_ne_zP operator) _ hr.1 hr.2) (by rw [hjcc])
  let ms1 : X64State := { ms with flags := flags, pc := ms.pc + BitVec.ofNat 64 len }
  let ms2 : X64State := { ms1 with
    pc := if taken then ms.pc + target else ms.pc + BitVec.ofNat 64 (len + 6) }
  have hstep0 : x64Next ms = ms1 := hstep len hdec0
  have hstep1 : x64Next ms1 = ms2 := by
    have hn := x64Next_jcc_long ms1 s1.memDomain (x64Cmp operator) _
      (x64Cmp_ne_zAlways operator) (x64Cmp_ne_zP operator) hr.1 hr.2 hb1 st.failed
    have hf : evalCond (x64Cmp operator) ms1.flags = taken := hflags
    have e1 : ms1.pc + BitVec.ofNat 64 6 + (target - BitVec.ofNat 64 (len + 6)) =
        ms.pc + target := by
      show ms.pc + BitVec.ofNat 64 len + BitVec.ofNat 64 6 + _ = _
      rw [BitVec.ofNat_add]
      bv_omega
    have e2 : ms1.pc + BitVec.ofNat 64 6 = ms.pc + BitVec.ofNat 64 (len + 6) := by
      show ms.pc + BitVec.ofNat 64 len + BitVec.ofNat 64 6 = _
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [hn, hf, e1, e2]
    show _ = { ms1 with pc := _ }
    split <;> rfl
  have hs2' : s2 = { s1 with
      failed := false
      pc := if taken then s1.pc + target else s1.pc + BitVec.ofNat 64 (len + 6) } := by
    rw [← hs2]
    split <;> rfl
  have hq : targetStateRel x64Target s2 ms2 := by
    rw [hs2']
    refine ⟨?_, ?_, st.mem, st.reg, st.fp⟩
    · show x64StateOk _ = true
      simp only [x64StateOk, ms2, ms1, st.failed, Bool.not_false]
    · show (if _ then ms.pc + target else ms.pc + BitVec.ofNat 64 (len + 6)) = _
      rw [st.pc]
  let t : Nat → X64State := fun k => match k with | 0 => ms | 1 => ms1 | _ => ms2
  let offs : Nat → Nat := fun k => match k with | 0 => 0 | 1 => len | _ => len + 6
  refine x64RunCase _ s1 s2 ms 1 t offs h hlen2 rfl ?_ ?_ ?_ ?_ (by rw [hs2']) hq
  · intro k hk
    interval_cases k
    · exact hstep0
    · exact hstep1
  · intro k h1 h2
    interval_cases k
    refine ⟨?_, fun x => rfl, rfl⟩
    show x64StateOk ms1 = true
    simp only [x64StateOk, ms1, st.failed, Bool.not_false]
  · intro k hk
    interval_cases k
    · show 0 < len + 6
      omega
    · show len < len + 6
      omega
  · intro k hk
    interval_cases k
    · refine ⟨insn, len, hdec0, ?_, htouched⟩
      intro j hj
      exact bytesInMemoryHOL_domain _ _ _ _ hb0 j (by rw [hlen]; exact hj)
    · refine ⟨_, 6, hdec1, ?_, ?_⟩
      · intro j hj
        exact bytesInMemoryHOL_domain _ _ _ _ hb1 j (by rw [hjcc]; exact hj)
      · intro a ha
        simp [x64Touched] at ha

/-! ## The store of an immediate -/

/-- The `storeImm` constructor of `encoder_correct x64Target`. -/
theorem case_storeImm (base : Nat) (offset value : Int) (s1 s2 : AsmState 64) (ms : X64State)
    (h : asmStep x64Config s1 (.ext (.storeImm base offset value)) s2 ∧
      targetStateRel x64Target s1 ms) :
    CaseGoal (.ext (.storeImm base offset value)) s1 s2 ms := by
  have st := x64Start _ s1 s2 ms h
  have hok : asmOkExact (.ext (.storeImm base offset value)) x64Config = true := by
    simpa [x64Target_config] using st.asmOk
  simp only [asmOkExact, asmExtOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨-, ⟨⟨hb, hoff⟩, hvlo⟩, hvhi⟩ := hok
  have hb16 := jumpReg_reg_lt base hb
  have hbr := st.reg base (regOk_of_asmRegOk base hb)
  obtain ⟨hlo, hhi⟩ := offsetBounds_of _ hoff
  have hval : (BitVec.ofInt 64 value).toInt = value := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    norm_num
    omega
  have hilo : -(2^31 : Int) ≤ (BitVec.ofInt 64 value).toInt := by rw [hval]; exact hvlo
  have hihi : (BitVec.ofInt 64 value).toInt < 2^31 := by rw [hval]; exact hvhi
  generalize hw : BitVec.ofInt 64 value = w at hilo hihi
  generalize hd : BitVec.ofInt 64 offset = disp at hlo hhi
  have hl := memTail_length_le 0 base disp
  have hlen : 0 < (encodeInsn (.movMI64 base disp w)).length := by
    rw [encodeInsn_movMI64 base disp w hb16 hlo hhi hilo hihi]
    simp
  have henc : x64Target.config.encode (.ext (.storeImm base offset value)) =
      encodeInsn (.movMI64 base disp w) := by
    rw [x64Target_config, x64Config_encode]
    refine x64Enc_of_flatMap _ _ ?_ (List.length_pos_iff.mp hlen)
    simp only [x64Ast, totalNum2Zreg_eq base hb16, hw, hd, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  have hs2 : s2 = updPc (s1.pc + BitVec.ofNat 64 (encodeInsn (.movMI64 base disp w)).length)
      (assertState (holAligned (holLOG2 8) (s1.regs base + disp))
        (writeMemWord (valueWidth := 64) (s1.regs base + disp) 8 w s1)) := by
    rw [← st.upd, henc]
    simp only [asmUpd, extUpd, storeValue, AsmSem.readReg, hw, hd, st.be, Bool.false_eq_true,
      ite_false]
  have hdom : ∀ k, k < 8 → s1.memDomain (s1.regs base + disp + BitVec.ofNat 64 k) := by
    refine writeMemWord_domain _ _ w s1 st.be ?_
    have hf := st.ok
    rw [hs2] at hf
    simp only [updPc, assertState, Bool.not_eq_true] at hf
    exact not_of_eq_false ((Bool.or_eq_false_iff).1 hf).2
  have hbm : bytesInMemoryHOL ms.pc (encodeInsn (.movMI64 base disp w)) ms.mem
      s1.memDomain := by
    have h' := st.bytesTarget
    rwa [henc, ← st.pc] at h'
  have hdec := decode_bytesInMemory _ _ ms.mem s1.memDomain _ _ hbm
    (decode_movMI64 base disp w hb16 hlo hhi hilo hihi) rfl
  have hnext : x64Next ms = { writeMemN ms 8 (readReg ms base + disp) w with
      pc := ms.pc + BitVec.ofNat 64 (encodeInsn (.movMI64 base disp w)).length } := by
    simp only [x64Next, st.failed, Bool.false_eq_true, ite_false, hdec, execInsn]
  have hs2dom : s2.memDomain = s1.memDomain := by
    rw [hs2]
    simp only [updPc, assertState, writeMemWord_memDomain]
  have hq : targetStateRel x64Target s2 (x64Next ms) := by
    rw [hnext]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [x64Target_stateOk, x64StateOk, writeMemN_failed, st.failed, Bool.not_false]
    · simp only [hs2, updPc]
      exact congrArg (· + _) st.pc
    · intro a ha
      show (writeMemN ms 8 (readReg ms base + disp) w).mem a = s2.mem a
      rw [hs2, hbr]
      simp only [updPc, assertState]
      exact (writeMemWord_mem_eight s1 ms _ w a st.be (st.mem a (hs2dom ▸ ha)).symm).symm
    · intro x hx
      show readReg (writeMemN ms 8 (readReg ms base + disp) w) x = s2.regs x
      rw [show readReg (writeMemN ms 8 (readReg ms base + disp) w) x = readReg ms x by
        simp only [readReg, writeMemN_regs], hs2]
      simp only [updPc, assertState, writeMemWord_regs]
      exact st.reg x hx
    · intro x hx
      simp only [x64Target_getFpReg, readXmm, writeMemN_xmm]
      rw [hs2]
      simp only [updPc, assertState, writeMemWord_fpRegs]
      exact st.fp x (by simpa [x64Target_config, x64Config] using hx)
  let t : Nat → X64State := fun k => match k with | 0 => ms | _ => x64Next ms
  let offs : Nat → Nat := fun k => match k with
    | 0 => 0 | _ => (encodeInsn (.movMI64 base disp w)).length
  refine x64RunCase _ s1 s2 ms 0 t offs h (congrArg List.length henc) rfl ?_ ?_ ?_ ?_ hs2dom hq
  · intro k hk
    interval_cases k
    rfl
  · intro k h1 h2
    omega
  · intro k hk
    interval_cases k
    exact hlen
  · intro k hk
    interval_cases k
    refine ⟨_, _, hdec, bytesInMemoryHOL_domain _ _ _ _ hbm, ?_⟩
    have hd' := hdom
    rw [← hbr] at hd'
    exact bytesAt_subset hd'

end Flapjack.Compiler.Encoders.X64
