module

public import Flapjack.Compiler.Encoders.X64.Machine.Decode
public import Flapjack.Compiler.Encoders.AsmSem.Step
public import Flapjack.Compiler.Backend.Semantics.WordSem.Inst

@[expose] public section

/-!
# Executing the decoded x86-64 subset

The closed model's arithmetic, flag and memory semantics.  Integer operations
follow x86-64's architectural effects; floating-point operations use the same
`holFp64*` functions that `asmSem`'s `fp_upd` uses, so the model's FP results
agree with the source semantics by construction.  This is not a port of the L3
`x64$Run` function.
-/

namespace Flapjack.Compiler.Encoders.X64

open Flapjack Compiler.Encoders.Asm Compiler.Encoders.AsmSem

/-- Parity of the low byte, in x86 `PF` form: true when the number of set bits
is even.  The XOR fold therefore starts from `true`, not `false`. -/
def parityByte (value : BitVec 64) : Bool :=
  (List.range 8).foldl (fun acc i => xor acc (value.toNat / 2 ^ i % 2 = 1)) true

/-- `PF` regression: a zero low byte has even parity, so `PF` is set. -/
theorem parityByte_zero : parityByte 0 = true := by decide

/-- `PF` regression: a low byte of `1` has odd parity, so `PF` is clear. -/
theorem parityByte_one : parityByte 1 = false := by decide

/-- Flags that the manual calls undefined after an instruction with these operands.  A step of the
model has one result, so each flag needs some value, which says nothing about the processor.  The
definition is `opaque`: no proof can find out a value.  The comparison with hardware
(`Test/X64Hardware.lean`) skips these flags. -/
opaque undefinedFlags (operands : List (BitVec 64)) (old : X64Flags) : X64Flags

/-- The flags produced by an addition. -/
def addFlags (a b : BitVec 64) : X64Flags :=
  let r := a + b
  { cf := decide (2 ^ 64 ≤ a.toNat + b.toNat)
    pf := parityByte r
    af := decide (16 ≤ a.toNat % 16 + b.toNat % 16)
    zf := r = 0
    sf := r.msb
    of := decide (r.toInt ≠ a.toInt + b.toInt) }

/-- The flags produced by a subtraction. -/
def subFlags (a b : BitVec 64) : X64Flags :=
  let r := a - b
  { cf := decide (a.toNat < b.toNat)
    pf := parityByte r
    af := decide (a.toNat % 16 < b.toNat % 16)
    zf := r = 0
    sf := r.msb
    of := decide (r.toInt ≠ a.toInt - b.toInt) }

/-- The flags produced by a subtraction of bytes: carry, sign and overflow are
those of the eight-bit result.  Intel SDM vol. 2B, "SUB—Subtract", and vol. 1,
section 3.4.3.1 "Status Flags". -/
def subFlags8 (a b : BitVec 8) : X64Flags :=
  let r := a - b
  { cf := decide (a.toNat < b.toNat)
    pf := parityByte (r.setWidth 64)
    af := decide (a.toNat % 16 < b.toNat % 16)
    zf := r = 0
    sf := r.msb
    of := decide (r.toInt ≠ a.toInt - b.toInt) }

/-- The flags produced by a logical operation (`and`, `or`, `xor`, `test`) with result `r`.
AF is undefined, and the argument `af` is its value. -/
def logicFlags (r : BitVec 64) (af : Bool) : X64Flags :=
  { cf := false, pf := parityByte r, af := af, zf := r = 0, sf := r.msb, of := false }

/-- The flags produced by `inc`. -/
def incFlags (a : BitVec 64) (old : X64Flags) : X64Flags :=
  let r := a + 1
  { old with
    pf := parityByte r
    af := a.toNat % 16 = 15
    zf := r = 0
    sf := r.msb
    of := a = BitVec.ofNat 64 (2 ^ 63 - 1) }

/-- The flags produced by `dec`. -/
def decFlags (a : BitVec 64) (old : X64Flags) : X64Flags :=
  let r := a - 1
  { old with
    pf := parityByte r
    af := a.toNat % 16 = 0
    zf := r = 0
    sf := r.msb
    of := a = BitVec.ofInt 64 (-(2 ^ 63)) }

/-- The flags produced by `adc` with carry-in `cin`. -/
def adcFlags (a b : BitVec 64) (cin : Bool) : X64Flags :=
  let c : Nat := if cin then 1 else 0
  let r := a + b + BitVec.ofNat 64 c
  { cf := decide (2 ^ 64 ≤ a.toNat + b.toNat + c)
    pf := parityByte r
    af := decide (16 ≤ a.toNat % 16 + b.toNat % 16 + c)
    zf := r = 0
    sf := r.msb
    of := decide (r.toInt ≠ a.toInt + b.toInt + c) }

/-- The flags produced by `sbb` with borrow `cin`.  Intel SDM vol. 2B, "SBB—Integer
Subtraction With Borrow": `DEST := DEST - (SRC + CF)`, and the flags are set according to the
result. -/
def sbbFlags (a b : BitVec 64) (cin : Bool) : X64Flags :=
  let c : Nat := if cin then 1 else 0
  let r := a - b - BitVec.ofNat 64 c
  { cf := decide (a.toNat < b.toNat + c)
    pf := parityByte r
    af := decide (a.toNat % 16 < b.toNat % 16 + c)
    zf := r = 0
    sf := r.msb
    of := decide (r.toInt ≠ a.toInt - b.toInt - c) }

/-- Evaluate a condition code against the flags. -/
def evalCond (cond : ZCond) (f : X64Flags) : Bool :=
  match cond with
  | .zO => f.of
  | .zNO => !f.of
  | .zB => f.cf
  | .zNB => !f.cf
  | .zE => f.zf
  | .zNE => !f.zf
  | .zNA => f.cf || f.zf
  | .zA => !f.cf && !f.zf
  | .zS => f.sf
  | .zNS => !f.sf
  | .zP => f.pf
  | .zNP => !f.pf
  | .zL => f.sf ≠ f.of
  | .zNL => f.sf = f.of
  | .zNG => f.zf || f.sf ≠ f.of
  | .zG => !f.zf && f.sf = f.of
  | .zAlways => true

/-- The value written by an arithmetic or logical binop. -/
def binopValue (op : ZBinopName) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .zadd | .zadc => a + b
  | .zsbb | .zsub | .zcmp => a - b
  | .zand | .ztest => a &&& b
  | .zor => a ||| b
  | .zxor => a ^^^ b
  -- Intel SDM vol. 2B, "SAL/SAR/SHL/SHR" and "RCL/RCR/ROL/ROR": "The count is masked to 5 bits
  -- (or 6 bits with a 64-bit operand)".
  | .zshl => a <<< (b.toNat % 64)
  | .zshr => a >>> (b.toNat % 64)
  | .zsar => BitVec.sshiftRight a (b.toNat % 64)
  | .zror => BitVec.rotateRight a (b.toNat % 64)
  | .zrol => BitVec.rotateLeft a (b.toNat % 64)
  | .zrcl | .zrcr => a

/-- The flags produced by a shift or rotation of `a` by `b`.  Intel SDM vol. 2B,
"SAL/SAR/SHL/SHR" and "RCL/RCR/ROL/ROR", "Flags Affected":
- no flag changes if the masked count is 0;
- CF is the last bit that was shifted out, or the bit that a rotation moved last;
- OF is defined for a count of 1 only;
- shifts set SF, ZF and PF from the result and leave AF undefined; rotations do not change
  these four. -/
def shiftFlags (op : ZBinopName) (a b : BitVec 64) (old : X64Flags) : X64Flags :=
  let n := b.toNat % 64
  let r := binopValue op a b
  let undefined := undefinedFlags [a, b] old
  let shifted (cf of : Bool) : X64Flags :=
    { cf := cf, pf := parityByte r, af := undefined.af, zf := r = 0, sf := r.msb
      of := if n = 1 then of else undefined.of }
  let rotated (cf of : Bool) : X64Flags :=
    { old with cf := cf, of := if n = 1 then of else undefined.of }
  if n = 0 then old
  else match op with
    | .zshl => shifted (a.getLsbD (64 - n)) (r.msb ^^ a.msb)
    | .zshr => shifted (a.getLsbD (n - 1)) a.msb
    | .zsar => shifted (a.getLsbD (n - 1)) false
    | .zror => rotated r.msb (r.msb ^^ r.getLsbD 62)
    | .zrol => rotated (r.getLsbD 0) (r.msb ^^ r.getLsbD 0)
    | _ => undefined

/-- The flags written by an arithmetic or logical binop. -/
def binopFlags (op : ZBinopName) (a b : BitVec 64) (old : X64Flags) : X64Flags :=
  match op with
  | .zadd => addFlags a b
  | .zadc => adcFlags a b old.cf
  | .zsbb => sbbFlags a b old.cf
  | .zsub | .zcmp => subFlags a b
  | .zand | .zor | .zxor | .ztest =>
      logicFlags (binopValue op a b) (undefinedFlags [a, b] old).af
  | .zshl | .zshr | .zsar | .zror | .zrol => shiftFlags op a b old
  -- `decode` rejects these two.
  | .zrcl | .zrcr => undefinedFlags [a, b] old

/-- The size in bytes of a memory operand. -/
def sizeBytes : ZSize → Nat
  | .z8 _ => 1
  | .z16 => 2
  | .z32 => 4
  | .z64 => 8

/-- Write a register with x86-64's zero-extension for 32-bit writes and
partial writes for 16/8-bit writes. -/
def writeRegSized (sz : ZSize) (dst : Nat) (value : BitVec 64) (s : X64State) : X64State :=
  match sz with
  | .z64 => writeReg s dst value
  | .z32 => writeReg s dst (BitVec.setWidth 64 (BitVec.setWidth 32 value))
  | .z16 =>
      let old := readReg s dst
      writeReg s dst (((BitVec.setWidth 64 (BitVec.setWidth 16 value)) |||
        (old &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 16))))
  | .z8 _ =>
      let old := readReg s dst
      writeReg s dst (((BitVec.setWidth 64 (BitVec.setWidth 8 value)) |||
        (old &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 8))))

/-- The effective address of a memory operand. -/
def effectiveAddress (s : X64State) (len : Nat) (rm : ZRM) : Option (BitVec 64) :=
  match rm with
  | .zr _ => none
  | .zm index base disp =>
      match index, base with
      | none, .regBase r => some (readReg s r + disp)
      | none, .ripBase => some (s.pc + BitVec.ofNat 64 len + disp)
      | none, .noBase => some disp
      | _, _ => none

/-- Logical right shift of each 64-bit lane of a 128-bit XMM value.
`psrlq` operates on the two packed 64-bit quadwords independently, so the
low lane must not receive bits from the high lane. -/
def psrlqLanes (v : BitVec 128) (n : Nat) : BitVec 128 :=
  ((((v >>> 64).setWidth 64) >>> n).setWidth 128) <<< 64 |||
    (((v.setWidth 64) >>> n).setWidth 128)

/-- Logical left shift of each 64-bit lane of a 128-bit XMM value. -/
def psllqLanes (v : BitVec 128) (n : Nat) : BitVec 128 :=
  ((((v >>> 64).setWidth 64) <<< n).setWidth 128) <<< 64 |||
    (((v.setWidth 64) <<< n).setWidth 128)

/-- Execute one SSE instruction.  The floating-point operations use the same
`holFp64*` functions as `fp_upd`, so their results agree with the source
semantics.  `sseMin`/`sseMax` are not emitted by the backend and are modelled
as the first operand. -/
noncomputable def execSSE (op : X64SSE) (s : X64State) : X64State :=
  match op with
  | .comisd dst src =>
      let a := readXmm s dst
      let b := readXmm s src
      let unordered := holFp64IsNan a || holFp64IsNan b
      -- Intel SDM vol. 2A, "COMISD": unordered sets ZF, PF and CF.
      { s with flags :=
          { cf := unordered || holFp64LessThan a b
            pf := unordered
            af := false
            zf := unordered || holFp64Equal a b
            sf := false
            of := false } }
  | .movsd dst src => writeXmm s dst (readXmm s src)
  | .pcmpeqq dst src =>
      let a := readXmm s dst
      let b := readXmm s src
      let mask : BitVec 128 := if a == b then BitVec.ofNat 128 (2 ^ 128 - 1) else 0
      { s with xmm := fun r => if r = dst % 8 then mask else s.xmm r }
  | .psrlqImm dst imm =>
      { s with xmm := fun r =>
          if r = dst % 8 then psrlqLanes (s.xmm (dst % 8)) imm.toNat else s.xmm r }
  | .psllqImm dst imm =>
      { s with xmm := fun r =>
          if r = dst % 8 then psllqLanes (s.xmm (dst % 8)) imm.toNat else s.xmm r }
  | .logicPD op dst src =>
      let a := readXmm s dst
      let b := readXmm s src
      let v := match op with
        | .sseAnd => a &&& b
        | .sseAndn => (~~~a) &&& b
        | .sseOr => a ||| b
        | .sseXor => a ^^^ b
      writeXmm s dst v
  | .sqrtsd dst src => writeXmm s dst (holFp64Sqrt .roundTiesToEven (readXmm s src))
  | .binSD bop dst src =>
      let a := readXmm s dst
      let b := readXmm s src
      let v := match bop with
        | .sseAdd => holFp64Add .roundTiesToEven a b
        | .sseSub => holFp64Sub .roundTiesToEven a b
        | .sseMul => holFp64Mul .roundTiesToEven a b
        | .sseDiv => holFp64Div .roundTiesToEven a b
        | .sseMin => a
        | .sseMax => a
      writeXmm s dst v
  | .movDQ toXmm quad xmm rm =>
      match rm with
      | .zr reg =>
          if toXmm then writeXmm s xmm (readReg s reg)
          else writeRegSized (if quad then .z64 else .z32) reg (readXmm s xmm) s
      | .zm _ _ _ =>
          match effectiveAddress s 0 rm with
          | some addr =>
              if toXmm then writeXmm s xmm (readMemN s (if quad then 8 else 4) addr)
              else writeMemN s (if quad then 8 else 4) addr (readXmm s xmm)
          | none => { s with failed := true }
  | .cvtpd2dq _truncate dst src =>
      match holFp64ToInt .roundTiesToEven (readXmm s src) with
      | none => { s with failed := true }
      | some integer =>
          let v : BitVec 32 := BitVec.ofInt 32 integer
          if v.toInt ≠ integer then { s with failed := true }
          else writeXmm s dst (BitVec.setWidth 64 v)
  | .pslldq dst imm =>
      { s with xmm := fun r =>
          if r = dst % 8 then (s.xmm (dst % 8)) <<< (8 * imm.toNat) else s.xmm r }
  | .psrldq dst imm =>
      { s with xmm := fun r =>
          if r = dst % 8 then (s.xmm (dst % 8)) >>> (8 * imm.toNat) else s.xmm r }
  | .cvtdq2pd dst src =>
      let integer := BitVec.setWidth 32 (readXmm s src)
      writeXmm s dst (holIntToFp64 .roundTiesToEven integer.toInt)

/-- The address `base + index * 2 ^ scale + disp` modulo 2^64.  Intel SDM vol. 1, section 3.7.5,
"Specifying an Offset": `Offset = Base + (Index * Scale) + Displacement`. -/
def addrValue (s : X64State) (index : Option (Nat × Nat)) (base : Nat) (disp : BitVec 64) :
    BitVec 64 :=
  match index with
  | some (scale, reg) => readReg s base + readReg s reg <<< scale + disp
  | none => readReg s base + disp

/-- The 32-bit moves and `lea` with the address `a` of their operand.  No flags are affected.  Intel SDM
vol. 2B, "MOV—Move": `DEST := SRC`; a 32-bit result is zero-extended to 64 bits (vol. 1, section
3.4.1.1).  Vol. 2A, "LEA—Load Effective Address": with 64-bit operand and address size,
`DEST := EffectiveAddress(SRC)`, and memory is not read. -/
def execAddrOp (op : X64AddrOp) (a : BitVec 64) (s : X64State) : X64State :=
  match op with
  | .load32 dst => writeRegSized .z32 dst (readMemN s 4 a) s
  | .store32 src => writeMemN s 4 a (readReg s src)
  | .lea dst => writeRegSized .z64 dst a s

/-- Execute one decoded instruction.  `len` is its encoded length, needed for
RIP-relative addressing.  The PC is advanced by `x64Next`, not here. -/
noncomputable def execInsn (i : X64Insn) (len : Nat) (s : X64State) : X64State :=
  match i with
  | .nop _ => s
  | .movRR sz dst src => writeRegSized sz dst (readReg s src) s
  | .movRI sz dst imm => writeRegSized sz dst imm s
  | .movRM sz dst base disp =>
      let addr := readReg s base + disp
      writeRegSized sz dst (readMemN s (sizeBytes sz) addr) s
  | .movMR sz src base disp =>
      let addr := readReg s base + disp
      writeMemN s (sizeBytes sz) addr (readReg s src)
  | .movzxRM sz1 _ dst base disp =>
      let addr := readReg s base + disp
      writeReg s dst (readMemN s (sizeBytes sz1) addr)
  | .binopRI op sz dst imm =>
      let a := readReg s dst
      -- `adc` and `sbb` include the incoming carry flag.
      let r :=
        match op with
        | .zadc => a + imm + BitVec.ofNat 64 (if s.flags.cf then 1 else 0)
        | .zsbb => a - imm - BitVec.ofNat 64 (if s.flags.cf then 1 else 0)
        | _ => binopValue op a imm
      let flags := binopFlags op a imm s.flags
      match op with
      | .zcmp | .ztest => { s with flags := flags }
      | _ => { (writeRegSized sz dst r s) with flags := flags }
  | .binopRR op sz dst src =>
      let a := readReg s dst
      let b := readReg s src
      -- `adc` and `sbb` include the incoming carry flag.
      let r :=
        match op with
        | .zadc => a + b + BitVec.ofNat 64 (if s.flags.cf then 1 else 0)
        | .zsbb => a - b - BitVec.ofNat 64 (if s.flags.cf then 1 else 0)
        | _ => binopValue op a b
      let flags := binopFlags op a b s.flags
      match op with
      | .zcmp | .ztest => { s with flags := flags }
      | _ => { (writeRegSized sz dst r s) with flags := flags }
  | .monop op sz dst =>
      let a := readReg s dst
      match op with
      | .znot => writeRegSized sz dst (~~~a) s
      | .zneg => { (writeRegSized sz dst (0 - a) s) with flags := subFlags 0 a }
      | .zinc => { (writeRegSized sz dst (a + 1) s) with flags := incFlags a s.flags }
      | .zdec => { (writeRegSized sz dst (a - 1) s) with flags := decFlags a s.flags }
  | .mul _ src =>
      let a := readReg s 0
      let b := readReg s src
      let p : BitVec 128 := (a.setWidth 128) * (b.setWidth 128)
      let hi : BitVec 64 := (p >>> 64).setWidth 64
      let s' := writeReg (writeReg s 0 (p.setWidth 64)) 2 hi
      -- Intel SDM vol. 2B, "MUL": SF, ZF, AF and PF are undefined.
      { s' with flags := { undefinedFlags [a, b] s.flags with cf := hi ≠ 0, of := hi ≠ 0 } }
  | .div _ src =>
      let hi := readReg s 2
      let lo := readReg s 0
      let d := readReg s src
      if d = 0 then { s with failed := true }
      else
        let n := hi.toNat * 2 ^ 64 + lo.toNat
        let q := n / d.toNat
        if q ≥ 2 ^ 64 then { s with failed := true }
        -- Intel SDM vol. 2A, "DIV": all six flags are undefined.
        else { writeReg (writeReg s 0 (BitVec.ofNat 64 q)) 2 (BitVec.ofNat 64 (n % d.toNat)) with
          flags := undefinedFlags [hi, lo, d] s.flags }
  | .cmc => { s with flags := { s.flags with cf := !s.flags.cf } }
  | .setcc cond haveRex dst =>
      let v : BitVec 64 := if evalCond cond s.flags then 1 else 0
      writeRegSized (.z8 haveRex) dst v s
  | .jcc cond imm =>
      if evalCond cond s.flags then { s with pc := s.pc + BitVec.ofNat 64 len + imm }
      else { s with pc := s.pc + BitVec.ofNat 64 len }
  | .jmp dst => { s with pc := readReg s dst }
  | .lea sz dst disp =>
      writeRegSized sz dst (s.pc + BitVec.ofNat 64 len + disp) s
  | .sse op => execSSE op s
  -- Intel SDM vol. 2A, "CMP—Compare Two Operands": `temp := SRC1 - SignExtend(SRC2)`,
  -- with the flags of `SUB` at the operand size; no operand is written.
  | .cmpMI8 base disp imm =>
      let a := s.mem (readReg s base + disp)
      { s with flags := subFlags8 a (imm.setWidth 8) }
  | .cmpRM64 reg base disp =>
      { s with flags := subFlags (readReg s reg) (readMemN s 8 (readReg s base + disp)) }
  | .cmpMR64 base disp reg =>
      { s with flags := subFlags (readMemN s 8 (readReg s base + disp)) (readReg s reg) }
  -- Intel SDM vol. 2B, "MOV—Move": `DEST := SRC`, no flags are affected.  The
  -- four-byte immediate is sign-extended to 64 bits, which `decode` has done.
  | .movMI64 base disp imm => writeMemN s 8 (readReg s base + disp) imm
  | .addr op index base disp => execAddrOp op (addrValue s index base disp) s

/-- One closed-model step: fetch and decode at RIP, execute, and advance or
branch.  A failed decode sets `failed`; a failed state stays failed. -/
noncomputable def x64Next (s : X64State) : X64State :=
  if s.failed then s
  else
    match decode (fun i => s.mem (s.pc + BitVec.ofNat 64 i)) with
    | some (insn, len) =>
        let s' := execInsn insn len s
        match insn with
        | .jcc _ _ => s'
        | .jmp _ => s'
        | _ => { s' with pc := s.pc + BitVec.ofNat 64 len }
    | none => { s with failed := true }

end Flapjack.Compiler.Encoders.X64
