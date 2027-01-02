module

public import Mathlib.Tactic
public import Flapjack.Compiler.Encoders.X64.Machine.MemDecodeProof
public import Flapjack.Compiler.Encoders.X64.Machine.DecodeCongr

@[expose] public section

/-!
# Decoder inverses for the comparisons with memory and the store of an immediate

`decode` recovers `cmpMI8`, `cmpRM64`, `cmpMR64` and `movMI64` from their
encodings.  The layout of the operand is the one of the loads and stores
(`eGenRmReg_regBase`); an immediate follows it.
-/

namespace Flapjack.Compiler.Encoders.X64

open Flapjack Compiler.Encoders.Asm

/-- ModRM, SIB and displacement of `[base+disp]` with the register field `reg`. -/
abbrev memTail (reg base : Nat) (disp : BitVec 64) : List (BitVec 8) :=
  [byte ((if disp = 0 ∧ base % 8 ≠ 5 then 0
          else if -128 ≤ disp.toInt ∧ disp.toInt ≤ 127 then 64 else 128) +
         8 * (reg % 8) + base % 8)] ++
  (if base % 8 = 4 then [byte 0x24] else []) ++
  (if disp = 0 ∧ base % 8 ≠ 5 then []
   else if -128 ≤ disp.toInt ∧ disp.toInt ≤ 127 then [byte disp.toNat]
   else [byte disp.toNat, byte (disp.toNat / 256), byte (disp.toNat / 65536),
     byte (disp.toNat / 16777216)])

/-- The length that `parseRM` reports for `memTail`. -/
theorem memTail_length (reg base : Nat) (disp : BitVec 64) :
    (memTail reg base disp).length = (if base % 8 = 4 then 1 else 0) +
      (if disp = 0 ∧ base % 8 ≠ 5 then 1
       else if -128 ≤ disp.toInt ∧ disp.toInt ≤ 127 then 2 else 5) := by
  unfold memTail
  split_ifs <;> simp

/-- A base register RBP or R13 always has a displacement. -/
theorem memTail_mod (base : Nat) (disp : BitVec 64) :
    ¬ ((if disp = 0 ∧ base % 8 ≠ 5 then 0
        else if -128 ≤ disp.toInt ∧ disp.toInt ≤ 127 then 1 else 2) = 0 ∧ base % 8 = 5) := by
  rintro ⟨h0, h5⟩
  by_cases h : disp = 0 ∧ base % 8 ≠ 5
  · exact h.2 h5
  · rw [ite_eq_right h] at h0
    split at h0 <;> omega

/-- Bytes after the end of a list do not change the bytes before it. -/
theorem byteListReader_append_lt (l m : List (BitVec 8)) (j : Nat) (hj : j < l.length) :
    byteListReader (l ++ m) j = byteListReader l j := by
  simp [byteListReader, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- Bytes after the end of a list are read from the second list. -/
theorem byteListReader_append_ge (l m : List (BitVec 8)) (j : Nat) :
    byteListReader (l ++ m) (l.length + j) = byteListReader m j := by
  simp [byteListReader, List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- `parseRM` after a REX prefix and an opcode, with any bytes behind the operand. -/
theorem parseRM_memTail_rex (b0 b1 : BitVec 8) (reg base : Nat) (hb : base < 16)
    (disp : BitVec 64) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31)
    (tail : List (BitVec 8)) :
    ∃ p, parseRM (byteListReader ([b0, b1] ++ memTail reg base disp ++ tail)) 2
        (decide (8 ≤ base)) = some p ∧ p.regBits = reg % 8 ∧
      p.rm = .zm none (.regBase base) disp ∧ p.len = (memTail reg base disp).length ∧
      ¬ (p.modBits = 0 ∧ base % 8 = 5) := by
  have h := parseRM_rmBase_z64 b0 b1 (reg % 8) base (by omega) hb disp hlo hhi
  rw [memTail_length]
  refine ⟨_, parseRM_congr_upto _ _ 2 _ _ h ?_, rfl, rfl, rfl, memTail_mod base disp⟩
  intro j hj
  have hl := memTail_length reg base disp
  have hj' : j < ([b0, b1] ++ memTail reg base disp).length := by
    rw [List.length_append, hl]
    exact hj
  rw [byteListReader_append_lt _ tail j hj']
  simp only [memTail, List.cons_append, List.nil_append]

/-- `parseRM` after an opcode without REX prefix, with any bytes behind the operand. -/
theorem parseRM_memTail_noRex (b : BitVec 8) (reg base : Nat) (hb : base < 8)
    (disp : BitVec 64) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31)
    (tail : List (BitVec 8)) :
    ∃ p, parseRM (byteListReader ([b] ++ memTail reg base disp ++ tail)) 1 false = some p ∧
      p.regBits = reg % 8 ∧ p.rm = .zm none (.regBase base) disp ∧
      p.len = (memTail reg base disp).length ∧ ¬ (p.modBits = 0 ∧ base % 8 = 5) := by
  have h := parseRM_rmBase_noRex b (reg % 8) base (by omega) hb disp hlo hhi
  rw [memTail_length]
  refine ⟨_, parseRM_congr_upto _ _ 1 _ _ h ?_, rfl, rfl, rfl, memTail_mod base disp⟩
  intro j hj
  have hl := memTail_length reg base disp
  have hj' : j < ([b] ++ memTail reg base disp).length := by
    rw [List.length_append, hl]
    exact hj
  rw [byteListReader_append_lt _ tail j hj']
  simp only [memTail, List.cons_append, List.nil_append]

/-- A successful `decodeMemForm` is the result of `decodeForm`. -/
theorem decodeForm_of_decodeMemForm (r : Nat → BitVec 8) (x : X64Insn × Nat)
    (h : decodeMemForm r = some x) : decodeForm r = some x := by
  unfold decodeForm
  rw [decodeNoRex_of_decodeMemForm r x h]
  dsimp only
  rw [h]

/-- `decodeForm` of a 64-bit form: REX.W, opcode, operand, then any bytes. -/
theorem decode_memTail_z64 (op reg base : Nat) (hr : reg < 16) (hb : base < 16)
    (disp : BitVec 64) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31)
    (tail r : List (BitVec 8)) (x : X64Insn × Nat)
    (hl : r = [byte (72 + (if 8 ≤ reg then 4 else 0) + (if 8 ≤ base then 1 else 0)), byte op] ++
      memTail reg base disp ++ tail)
    (hx : memFormOfOpcode (byteListReader r) (byte op).toNat true (reg % 8) reg base disp
      (2 + (memTail reg base disp).length) = some x) :
    decodeForm (byteListReader r) = some x := by
  apply decodeForm_of_decodeMemForm
  obtain ⟨p, hp, hreg, hrm, hlen, hmod5⟩ := parseRM_memTail_rex (byte (72 + (if 8 ≤ reg then 4 else 0) +
    (if 8 ≤ base then 1 else 0))) (byte op) reg base hb disp hlo hhi tail
  rw [← hl] at hp
  have h1 : byteListReader r 1 = byte op := by rw [hl]; rfl
  have hrex : rexBits (byteListReader r) =
      (1, true, decide (8 ≤ reg), false, decide (8 ≤ base)) := by
    have h0 : byteListReader r 0 = byte (72 + (if 8 ≤ reg then 4 else 0) +
      (if 8 ≤ base then 1 else 0)) := by rw [hl]; rfl
    unfold rexBits
    rw [h0]
    by_cases h1 : 8 ≤ reg <;> by_cases h2 : 8 ≤ base <;> simp [h1, h2]
  have hreg' : (if decide (8 ≤ reg) = true then 8 else 0) + reg % 8 = reg := by
    by_cases h : 8 ≤ reg <;> simp [h] <;> omega
  unfold decodeMemForm
  rw [hrex]
  simp only [Bool.false_eq_true, ite_false, hp, hrm, baseOfRM, h1, hreg, hreg', hlen]
  rw [ite_eq_right hmod5]
  exact hx

/-- `decode` of the byte comparison: optional REX.B, opcode, operand, then any bytes. -/
theorem decode_memTail_z8 (op reg base : Nat) (hr : reg < 8) (hb : base < 16)
    (hop : (byte op).toNat < 0x40 ∨ 0x4F < (byte op).toNat)
    (disp : BitVec 64) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31)
    (tail r : List (BitVec 8)) (x : X64Insn × Nat)
    (hl : r = (if 8 ≤ base then [byte 0x41] else []) ++ [byte op] ++
      memTail reg base disp ++ tail)
    (hx : memFormOfOpcode (byteListReader r) (byte op).toNat false reg reg base disp
      ((if 8 ≤ base then 1 else 0) + 1 + (memTail reg base disp).length) = some x) :
    decodeForm (byteListReader r) = some x := by
  apply decodeForm_of_decodeMemForm
  have hmod : reg % 8 = reg := Nat.mod_eq_of_lt hr
  by_cases h8 : 8 ≤ base
  · obtain ⟨p, hp, hreg, hrm, hlen, hmod5⟩ :=
      parseRM_memTail_rex (byte 0x41) (byte op) reg base hb disp hlo hhi tail
    simp only [h8, ite_true, decide_true] at hl hx hp
    have hl' : r = [byte 0x41, byte op] ++ memTail reg base disp ++ tail := hl
    rw [← hl'] at hp
    have h1 : byteListReader r 1 = byte op := by rw [hl']; rfl
    have hrex : rexBits (byteListReader r) = (1, false, false, false, true) := by
      have h0 : byteListReader r 0 = byte 0x41 := by rw [hl']; rfl
      unfold rexBits
      rw [h0]
      decide
    unfold decodeMemForm
    rw [hrex]
    simp only [Bool.false_eq_true, ite_false, hp, hrm, baseOfRM, h1, hreg, hmod, hlen,
      Nat.zero_add]
    rw [ite_eq_right hmod5]
    exact hx
  · obtain ⟨p, hp, hreg, hrm, hlen, hmod5⟩ :=
      parseRM_memTail_noRex (byte op) reg base (by omega) disp hlo hhi tail
    simp only [h8, ite_false, List.nil_append] at hl hx
    rw [← hl] at hp
    have h1 : byteListReader r 0 = byte op := by rw [hl]; rfl
    have hrex : rexBits (byteListReader r) = (0, false, false, false, false) := by
      unfold rexBits
      rw [h1]
      have : (decide (0x40 ≤ (byte op).toNat) && decide ((byte op).toNat ≤ 0x4F)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [this, Bool.false_eq_true, ite_false]
    unfold decodeMemForm
    rw [hrex]
    simp only [Bool.false_eq_true, ite_false, hp, hrm, baseOfRM, h1, hreg, hmod, hlen,
      Nat.zero_add]
    rw [ite_eq_right hmod5]
    exact hx

/-! ## Encoded bytes -/

/-- An operand that `eGenRmReg` encodes has a `ModRM`. -/
theorem eRmImm_z64 (rm : ZRM) (imm : BitVec 64) (opc1 : BitVec 4) (opc2 : BitVec 8)
    (l : List (BitVec 8)) (hi : eImm32 imm = some l)
    (hne : eGenRmReg .z64 rm opc1 [] opc2 none ≠ []) :
    eRmImm .z64 rm imm opc1 opc2 = eGenRmReg .z64 rm opc1 [] opc2 none ++ l := by
  unfold eRmImm
  unfold eGenRmReg at hne ⊢
  cases h : eModRM opc1 rm with
  | none => simp [h] at hne
  | some q => simp [eOpsizeImm, eOpsize, hi]

/-- The byte form of `eRmImm`, as `eRmImm_z64`. -/
theorem eRmImm_z8 (rm : ZRM) (imm : BitVec 64) (opc1 : BitVec 4) (opc2 : BitVec 8)
    (l : List (BitVec 8)) (hi : eImm8 imm = some l)
    (hne : eGenRmReg (.z8 false) rm opc1 [] opc2 none ≠ []) :
    eRmImm (.z8 false) rm imm opc1 opc2 = eGenRmReg (.z8 false) rm opc1 [] opc2 none ++ l := by
  unfold eRmImm
  unfold eGenRmReg at hne ⊢
  cases h : eModRM opc1 rm with
  | none => simp [h] at hne
  | some q => simp [eOpsizeImm, eOpsize, hi]

/-- The bytes of `cmp reg, qword [base+disp]`. -/
theorem encodeInsn_cmpRM64 (reg base : Nat) (hr : reg < 16) (hb : base < 16)
    (disp : BitVec 64) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    encodeInsn (.cmpRM64 reg base disp) =
      [byte (72 + (if 8 ≤ reg then 4 else 0) + (if 8 ≤ base then 1 else 0)), byte 0x3B] ++
        memTail reg base disp ++ [] := by
  rw [encodeInsn, eGenRmReg_regBase .z64 reg base hr hb disp hlo hhi [] (byte 0x3A) none]
  simp only [List.append_nil, List.append_assoc]
  rfl

/-- The bytes of `cmp qword [base+disp], reg`. -/
theorem encodeInsn_cmpMR64 (base : Nat) (disp : BitVec 64) (reg : Nat) (hr : reg < 16)
    (hb : base < 16) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    encodeInsn (.cmpMR64 base disp reg) =
      [byte (72 + (if 8 ≤ reg then 4 else 0) + (if 8 ≤ base then 1 else 0)), byte 0x39] ++
        memTail reg base disp ++ [] := by
  rw [encodeInsn, eGenRmReg_regBase .z64 reg base hr hb disp hlo hhi [] (byte 0x38) none]
  simp only [List.append_nil, List.append_assoc]
  rfl

/-- The bytes of `mov qword [base+disp], imm32`. -/
theorem encodeInsn_movMI64 (base : Nat) (disp imm : BitVec 64) (hb : base < 16)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31)
    (hilo : -(2^31 : Int) ≤ imm.toInt) (hihi : imm.toInt < 2^31) :
    encodeInsn (.movMI64 base disp imm) =
      [byte (72 + (if 8 ≤ 0 then 4 else 0) + (if 8 ≤ base then 1 else 0)), byte 0xC7] ++
        memTail 0 base disp ++ [byte imm.toNat, byte (imm.toNat / 2 ^ 8),
          byte (imm.toNat / 2 ^ 16), byte (imm.toNat / 2 ^ 24)] := by
  have hi : eImm32 imm = some [byte imm.toNat, byte (imm.toNat / 2 ^ 8),
      byte (imm.toNat / 2 ^ 16), byte (imm.toNat / 2 ^ 24)] := by
    unfold eImm32
    rw [ite_eq_left ⟨hilo, by omega⟩]
  have hg := eGenRmReg_regBase .z64 0 base (by omega) hb disp hlo hhi [] (byte 0xC6) none
  rw [encodeInsn, eRmImm_z64 _ imm 0 (byte 0xC6) _ hi
    (by rw [show (0 : BitVec 4) = BitVec.ofNat 4 0 from rfl, hg]; simp),
    show (0 : BitVec 4) = BitVec.ofNat 4 0 from rfl, hg]
  simp only [List.append_nil, List.append_assoc]
  rfl

/-- The bytes of `cmp byte [base+disp], imm8`. -/
theorem encodeInsn_cmpMI8 (base : Nat) (disp imm : BitVec 64) (hb : base < 16)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31)
    (hi8 : -128 ≤ imm.toInt ∧ imm.toInt ≤ 127) :
    encodeInsn (.cmpMI8 base disp imm) =
      (if 8 ≤ base then [byte 0x41] else []) ++ [byte 0x80] ++ memTail 7 base disp ++
        [byte imm.toNat] := by
  have hi : eImm8 imm = some [byte imm.toNat] := by
    unfold eImm8
    rw [ite_eq_left hi8]
  have hg := eGenRmReg_regBase (.z8 false) 7 base (by omega) hb disp hlo hhi [] (byte 0x80) none
  rw [encodeInsn, eRmImm_z8 _ imm _ (byte 0x80) _ hi (by rw [hg]; simp), hg]
  by_cases h8 : 8 ≤ base <;> simp [h8]

/-! ## The inverses -/

/-- `decode` recovers `cmp reg, qword [base+disp]`. -/
theorem decode_cmpRM64 (reg base : Nat) (hr : reg < 16) (hb : base < 16)
    (disp : BitVec 64) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    decodeForm (byteListReader (encodeInsn (.cmpRM64 reg base disp))) =
      some (.cmpRM64 reg base disp, (encodeInsn (.cmpRM64 reg base disp)).length) := by
  rw [encodeInsn_cmpRM64 reg base hr hb disp hlo hhi]
  refine decode_memTail_z64 0x3B reg base hr hb disp hlo hhi [] _ _ rfl ?_
  simp only [List.append_nil, List.length_append]
  rfl

/-- `decode` recovers `cmp qword [base+disp], reg`. -/
theorem decode_cmpMR64 (base : Nat) (disp : BitVec 64) (reg : Nat) (hr : reg < 16)
    (hb : base < 16) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    decodeForm (byteListReader (encodeInsn (.cmpMR64 base disp reg))) =
      some (.cmpMR64 base disp reg, (encodeInsn (.cmpMR64 base disp reg)).length) := by
  rw [encodeInsn_cmpMR64 base disp reg hr hb hlo hhi]
  refine decode_memTail_z64 0x39 reg base hr hb disp hlo hhi [] _ _ rfl ?_
  simp only [List.append_nil, List.length_append]
  rfl

/-- `decode` recovers `mov qword [base+disp], imm32`. -/
theorem decode_movMI64 (base : Nat) (disp imm : BitVec 64) (hb : base < 16)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31)
    (hilo : -(2^31 : Int) ≤ imm.toInt) (hihi : imm.toInt < 2^31) :
    decodeForm (byteListReader (encodeInsn (.movMI64 base disp imm))) =
      some (.movMI64 base disp imm, (encodeInsn (.movMI64 base disp imm)).length) := by
  rw [encodeInsn_movMI64 base disp imm hb hlo hhi hilo hihi]
  refine decode_memTail_z64 0xC7 0 base (by omega) hb disp hlo hhi _ _ _ rfl ?_
  have himm := imm32_eImm32_at imm (2 + (memTail 0 base disp).length)
    (byteListReader ([byte (72 + (if 8 ≤ 0 then 4 else 0) + (if 8 ≤ base then 1 else 0)),
      byte 0xC7] ++ memTail 0 base disp ++ [byte imm.toNat, byte (imm.toNat / 2 ^ 8),
          byte (imm.toNat / 2 ^ 16), byte (imm.toNat / 2 ^ 24)])) (by
      intro j hj
      have h := byteListReader_append_ge ([byte (72 + (if 8 ≤ 0 then 4 else 0) +
        (if 8 ≤ base then 1 else 0)), byte 0xC7] ++ memTail 0 base disp)
        [byte imm.toNat, byte (imm.toNat / 2 ^ 8), byte (imm.toNat / 2 ^ 16),
          byte (imm.toNat / 2 ^ 24)] j
      rw [List.length_append] at h
      refine Eq.trans h ?_
      interval_cases j <;> simp [byteListReader]) hilo hihi
  have hop : (byte 0xC7).toNat = 0xC7 := rfl
  simp only [memFormOfOpcode, hop, ite_true, himm]
  simp only [List.length_append]
  rfl

/-- `decode` recovers `cmp byte [base+disp], imm8`. -/
theorem decode_cmpMI8 (base : Nat) (disp imm : BitVec 64) (hb : base < 16)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31)
    (hi8 : -128 ≤ imm.toInt ∧ imm.toInt ≤ 127) :
    decodeForm (byteListReader (encodeInsn (.cmpMI8 base disp imm))) =
      some (.cmpMI8 base disp imm, (encodeInsn (.cmpMI8 base disp imm)).length) := by
  rw [encodeInsn_cmpMI8 base disp imm hb hlo hhi hi8]
  refine decode_memTail_z8 0x80 7 base (by omega) hb (by decide) disp hlo hhi _ _ _ rfl ?_
  have himm := imm8_at imm ((if 8 ≤ base then 1 else 0) + 1 + (memTail 7 base disp).length)
    (byteListReader ((if 8 ≤ base then [byte 0x41] else []) ++ [byte 0x80] ++
      memTail 7 base disp ++ [byte imm.toNat])) (by
      have h := byteListReader_append_ge ((if 8 ≤ base then [byte 0x41] else []) ++
        [byte 0x80] ++ memTail 7 base disp) [byte imm.toNat] 0
      refine Eq.trans (congrArg _ ?_) h
      generalize memTail 7 base disp = tail
      by_cases h8 : 8 ≤ base <;> simp [h8] <;> omega) hi8.1 (by omega)
  have hop : (byte 0x80).toNat = 0x80 := rfl
  simp only [memFormOfOpcode, hop, ite_true, himm]
  simp only [List.length_append]
  by_cases h8 : 8 ≤ base <;> simp only [h8, ite_true, ite_false, List.length_cons, List.length_nil]

end Flapjack.Compiler.Encoders.X64
