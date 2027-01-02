module

public import Flapjack.Compiler.Encoders.X64.Machine.State
public import Flapjack.Compiler.Encoders.X64.Encode

@[expose] public section

/-!
# Decoding the x86-64 machine-code subset

This is the inverse of `encodeInsn` on the instruction forms that `x64Ast`
emits.  It is not a decoder for the full L3 `Decode` function: prefixes other
than the emitted REX/mandatory SSE prefixes, segment overrides, and the many
instruction forms the backend never emits are rejected.  `DecodeProof` proves
the round-trip on every emitted form.

`decodeForm` reads the opcode and the operands.  `decode` is the decoder of the
machine: it accepts a result of `decodeForm` only if the encoder gives back the same
bytes, and only for instructions that `execInsn` describes as the processor does.
-/

namespace Flapjack.Compiler.Encoders.X64

/-- The `i`-th byte of a byte list, with a zero default past the end. -/
abbrev byteListReader (bs : List (BitVec 8)) : Nat → BitVec 8 :=
  fun i => bs.getD i 0

/-- Zero-extended little-endian 32-bit immediate at byte offset `off`. -/
def le32 (r : Nat → BitVec 8) (off : Nat) : BitVec 32 :=
  (r off).setWidth 32 ||| ((r (off + 1)).setWidth 32 <<< 8) |||
    ((r (off + 2)).setWidth 32 <<< 16) ||| ((r (off + 3)).setWidth 32 <<< 24)

/-- Little-endian 64-bit immediate at byte offset `off`. -/
def le64 (r : Nat → BitVec 8) (off : Nat) : BitVec 64 :=
  (r off).setWidth 64 ||| ((r (off + 1)).setWidth 64 <<< 8) |||
    ((r (off + 2)).setWidth 64 <<< 16) ||| ((r (off + 3)).setWidth 64 <<< 24) |||
    ((r (off + 4)).setWidth 64 <<< 32) ||| ((r (off + 5)).setWidth 64 <<< 40) |||
    ((r (off + 6)).setWidth 64 <<< 48) ||| ((r (off + 7)).setWidth 64 <<< 56)

/-- Sign-extended 8-bit immediate at byte offset `off`. -/
def imm8 (r : Nat → BitVec 8) (off : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (r off).toInt

/-- Sign-extended 32-bit immediate at byte offset `off`. -/
def imm32 (r : Nat → BitVec 8) (off : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (le32 r off).toInt

/-- A parsed ModRM operand: its `mod` and `reg` fields, the decoded `rm`, and
the number of bytes consumed (ModRM, SIB and displacement). -/
structure ParsedRM where
  modBits : Nat
  regBits : Nat
  rm : ZRM
  len : Nat
  deriving Repr, DecidableEq

/-- The register number of a register operand (zero for memory operands). -/
def ZRM.regOf : ZRM → Nat
  | .zr reg => reg
  | .zm _ _ _ => 0

/-- Parse a ModRM operand at byte offset `off`.  Only the emitted forms are
recognized: register operands, base-register operands without an index, and
RIP-relative operands. -/
def parseRM (r : Nat → BitVec 8) (off : Nat) (rexB : Bool) : Option ParsedRM :=
  let m := (r off).toNat
  let modBits := m / 64
  let regBits := (m / 8) % 8
  let rmBits := m % 8
  let hi := if rexB then 8 else 0
  if modBits = 3 then
    some { modBits := 3, regBits := regBits, rm := .zr (hi + rmBits), len := 1 }
  else if rmBits = 4 then
    let sib := (r (off + 1)).toNat
    let indexBits := (sib / 8) % 8
    let baseBits := sib % 8
    if indexBits ≠ 4 then none
    else
      let baseReg := hi + baseBits
      if modBits = 0 && baseBits = 5 then
        some { modBits := modBits, regBits := regBits, rm := .zm none (.regBase baseReg) (imm32 r (off + 2)), len := 6 }
      else if modBits = 0 then
        some { modBits := modBits, regBits := regBits, rm := .zm none (.regBase baseReg) 0, len := 2 }
      else if modBits = 1 then
        some { modBits := modBits, regBits := regBits, rm := .zm none (.regBase baseReg) (imm8 r (off + 2)), len := 3 }
      else
        some { modBits := modBits, regBits := regBits, rm := .zm none (.regBase baseReg) (imm32 r (off + 2)), len := 6 }
  else if modBits = 0 && rmBits = 5 then
    some { modBits := modBits, regBits := regBits, rm := .zm none .ripBase (imm32 r (off + 1)), len := 5 }
  else
    let baseReg := hi + rmBits
    if modBits = 0 then
      some { modBits := modBits, regBits := regBits, rm := .zm none (.regBase baseReg) 0, len := 1 }
    else if modBits = 1 then
      some { modBits := modBits, regBits := regBits, rm := .zm none (.regBase baseReg) (imm8 r (off + 1)), len := 2 }
    else
      some { modBits := modBits, regBits := regBits, rm := .zm none (.regBase baseReg) (imm32 r (off + 1)), len := 5 }

/-- Decode the `Zbinop_name` of an ALU opcode byte. -/
def binopOfOpcode (opcode : Nat) : Option ZBinopName :=
  match opcode with
  | 0x01 => some .zadd
  | 0x09 => some .zor
  | 0x11 => some .zadc
  | 0x19 => some .zsbb
  | 0x21 => some .zand
  | 0x29 => some .zsub
  | 0x31 => some .zxor
  | 0x39 => some .zcmp
  | _ => none

/-- Decode the group-1 opcode-extension digit (`0x83`/`0x81`). -/
def binopOfExt (ext : Nat) : Option ZBinopName :=
  match ext with
  | 0 => some .zadd
  | 1 => some .zor
  | 2 => some .zadc
  | 3 => some .zsbb
  | 4 => some .zand
  | 5 => some .zsub
  | 6 => some .zxor
  | 7 => some .zcmp
  | _ => none

/-- Decode the shift opcode-extension digit. -/
def shiftOfExt (ext : Nat) : Option ZBinopName :=
  match ext with
  | 1 => some .zror
  | 4 => some .zshl
  | 5 => some .zshr
  | 7 => some .zsar
  | _ => none

/-- Decode the group-3 opcode-extension digit. -/
def group3OfExt (ext : Nat) (reg : Nat) : Option X64Insn :=
  match ext with
  | 2 => some (.monop .znot .z64 reg)
  | 3 => some (.monop .zneg .z64 reg)
  | 4 => some (.mul .z64 reg)
  | 6 => some (.div .z64 reg)
  | _ => none

/-- Decode the group-5 opcode-extension digit. -/
def group5OfExt (ext : Nat) (reg : Nat) : Option X64Insn :=
  match ext with
  | 0 => some (.monop .zinc .z64 reg)
  | 1 => some (.monop .zdec .z64 reg)
  | 4 => some (.jmp reg)
  | _ => none

/-- Decode a memory operand with a base register into a load/store operand. -/
def baseOfRM (rm : ZRM) : Option (Nat × BitVec 64) :=
  match rm with
  | .zm none (.regBase base) disp => some (base, disp)
  | _ => none

/-- Decode the SSE `sse_logic` selector. -/
def logicOfCode (code : Nat) : Option SSELogic :=
  match code with
  | 0 => some .sseAnd
  | 1 => some .sseAndn
  | 2 => some .sseOr
  | 3 => some .sseXor
  | _ => none

/-- Decode the SSE `sse_binop` selector. -/
def sseBinopOfCode (code : Nat) : Option SSEBinop :=
  match code with
  | 0 => some .sseAdd
  | 1 => some .sseMul
  | 4 => some .sseSub
  | 5 => some .sseMin
  | 6 => some .sseDiv
  | 7 => some .sseMax
  | _ => none

/-- Decode a conditional code (`0F 8x` / `0F 9x` / `7x`). -/
def condOfCode (code : Nat) : Option ZCond :=
  match code with
  | 0 => some .zO
  | 1 => some .zNO
  | 2 => some .zB
  | 3 => some .zNB
  | 4 => some .zE
  | 5 => some .zNE
  | 6 => some .zNA
  | 7 => some .zA
  | 8 => some .zS
  | 9 => some .zNS
  | 10 => some .zP
  | 11 => some .zNP
  | 12 => some .zL
  | 13 => some .zNL
  | 14 => some .zNG
  | 15 => some .zG
  | _ => none

/-- Decode the SSE forms after the mandatory prefix, an optional REX byte, and
the `0F` escape.  `off` is the offset of the byte after `0F`. -/
def decodeSSE (r : Nat → BitVec 8) (off : Nat) (mandatory : Nat)
    (hasRex rexW rexR rexB : Bool) : Option (X64Insn × Nat) :=
  let base := 3 + (if hasRex then 1 else 0)
  let op := (r off).toNat
  let regOf (p : ParsedRM) : Nat := (if rexR then 8 else 0) + p.regBits
  if mandatory = 0x66 then
    if op = 0x2F then
      match parseRM r (off + 1) rexB with
      | some p => some (.sse (.comisd (regOf p) p.rm.regOf), base + p.len)
      | none => none
    else if op = 0x38 then
      if (r (off + 1)).toNat = 0x29 then
        match parseRM r (off + 2) rexB with
        | some p => some (.sse (.pcmpeqq (regOf p) p.rm.regOf), base + 1 + p.len)
        | none => none
      else none
    else if op = 0x73 then
      match parseRM r (off + 1) rexB with
      | some p =>
          let imm := r (off + 1 + p.len)
          if p.modBits = 3 then
            if p.regBits = 2 then some (.sse (.psrlqImm p.rm.regOf imm), base + 1 + p.len)
            else if p.regBits = 6 then some (.sse (.psllqImm p.rm.regOf imm), base + 1 + p.len)
            else if p.regBits = 3 then some (.sse (.psrldq p.rm.regOf imm), base + 1 + p.len)
            else if p.regBits = 7 then some (.sse (.pslldq p.rm.regOf imm), base + 1 + p.len)
            else none
          else none
      | none => none
    else if 0x54 ≤ op && op ≤ 0x57 then
      match parseRM r (off + 1) rexB with
      | some p =>
          match logicOfCode (op - 0x54) with
          | some logic => some (.sse (.logicPD logic (regOf p) p.rm.regOf), base + p.len)
          | none => none
      | none => none
    else if op = 0x6E then
      match parseRM r (off + 1) rexB with
      | some p => some (.sse (.movDQ true rexW (regOf p) p.rm), base + p.len)
      | none => none
    else if op = 0x7E then
      match parseRM r (off + 1) rexB with
      | some p => some (.sse (.movDQ false rexW (regOf p) p.rm), base + p.len)
      | none => none
    else if op = 0xE6 then
      match parseRM r (off + 1) rexB with
      | some p => some (.sse (.cvtpd2dq true (regOf p) p.rm.regOf), base + p.len)
      | none => none
    else none
  else if mandatory = 0xF2 then
    if op = 0x10 then
      match parseRM r (off + 1) rexB with
      | some p => some (.sse (.movsd (regOf p) p.rm.regOf), base + p.len)
      | none => none
    else if op = 0x51 then
      match parseRM r (off + 1) rexB with
      | some p => some (.sse (.sqrtsd (regOf p) p.rm.regOf), base + p.len)
      | none => none
    else if 0x58 ≤ op && op ≤ 0x5F then
      match parseRM r (off + 1) rexB with
      | some p =>
          match sseBinopOfCode (op - 0x58) with
          | some bop => some (.sse (.binSD bop (regOf p) p.rm.regOf), base + p.len)
          | none => none
      | none => none
    else if op = 0xE6 then
      match parseRM r (off + 1) rexB with
      | some p => some (.sse (.cvtpd2dq false (regOf p) p.rm.regOf), base + p.len)
      | none => none
    else none
  else if mandatory = 0xF3 then
    if op = 0xE6 then
      match parseRM r (off + 1) rexB with
      | some p => some (.sse (.cvtdq2pd (regOf p) p.rm.regOf), base + p.len)
      | none => none
    else none
  else none

/-- Decode an ALU register-register opcode (`0x01`..`0x39`, `0x85`). -/
def binopReg (opcode off : Nat) (r : Nat → BitVec 8) (hi : Nat) (rexW rexB : Bool) :
    Option (X64Insn × Nat) :=
  let sz := if rexW then ZSize.z64 else ZSize.z32
  let bop := if opcode = 0x85 then ZBinopName.ztest
    else if opcode = 0x01 then .zadd else if opcode = 0x09 then .zor
    else if opcode = 0x11 then .zadc else if opcode = 0x19 then .zsbb
    else if opcode = 0x21 then .zand else if opcode = 0x29 then .zsub
    else if opcode = 0x31 then .zxor else .zcmp
  match parseRM r off rexB with
  | some p =>
      if p.modBits = 3 then
        some (.binopRR bop sz p.rm.regOf (hi + p.regBits), off + p.len)
      else none
  | none => none

/-- Decode a `mov` immediate form (`0xB8 + r`). -/
def movImm (low : Nat) (r : Nat → BitVec 8) (rexB rexW : Bool) : Option (X64Insn × Nat) :=
  let dst := low + (if rexB then 8 else 0)
  if rexW then some (.movRI .z64 dst (le64 r 2), 10)
  else some (.movRI .z32 dst (imm32 r 2), 6)

/-- Decode one instruction whose first byte is a REX prefix. -/
def decodeRex (r : Nat → BitVec 8) (rexW rexR rexB : Bool) : Option (X64Insn × Nat) :=
  let op := (r 1).toNat
  let hi := if rexR then 8 else 0
  match op with
  | 0x05 => some (.binopRI .zadd .z64 0 (imm32 r 2), 6)
  | 0x0D => some (.binopRI .zor .z64 0 (imm32 r 2), 6)
  | 0x15 => some (.binopRI .zadc .z64 0 (imm32 r 2), 6)
  | 0x1D => some (.binopRI .zsbb .z64 0 (imm32 r 2), 6)
  | 0x25 => some (.binopRI .zand .z64 0 (imm32 r 2), 6)
  | 0x2D => some (.binopRI .zsub .z64 0 (imm32 r 2), 6)
  | 0x35 => some (.binopRI .zxor .z64 0 (imm32 r 2), 6)
  | 0x3D => some (.binopRI .zcmp .z64 0 (imm32 r 2), 6)
  | 0xA9 => some (.binopRI .ztest .z64 0 (imm32 r 2), 6)
  | 0x88 =>
      match parseRM r 2 rexB with
      | some p =>
          if p.modBits = 3 then some (.movRR (.z8 true) p.rm.regOf (hi + p.regBits), 2 + p.len)
          else
            match baseOfRM p.rm with
            | some (base, disp) => some (.movMR (.z8 true) (hi + p.regBits) base disp, 2 + p.len)
            | none => none
      | none => none
  | 0x89 =>
      let sz := if rexW then ZSize.z64 else ZSize.z32
      match parseRM r 2 rexB with
      | some p =>
          if p.modBits = 3 then some (.movRR sz p.rm.regOf (hi + p.regBits), 2 + p.len)
          else
            match baseOfRM p.rm with
            | some (base, disp) => some (.movMR sz (hi + p.regBits) base disp, 2 + p.len)
            | none => none
      | none => none
  | 0x8B =>
      let sz := if rexW then ZSize.z64 else ZSize.z32
      match parseRM r 2 rexB with
      | some p =>
          if p.modBits = 3 then none
          else
            match baseOfRM p.rm with
            | some (base, disp) => some (.movRM sz (hi + p.regBits) base disp, 2 + p.len)
            | none => none
      | none => none
  | 0x01 => binopReg 0x01 2 r hi rexW rexB
  | 0x09 => binopReg 0x09 2 r hi rexW rexB
  | 0x11 => binopReg 0x11 2 r hi rexW rexB
  | 0x19 => binopReg 0x19 2 r hi rexW rexB
  | 0x21 => binopReg 0x21 2 r hi rexW rexB
  | 0x29 => binopReg 0x29 2 r hi rexW rexB
  | 0x31 => binopReg 0x31 2 r hi rexW rexB
  | 0x39 => binopReg 0x39 2 r hi rexW rexB
  | 0x85 => binopReg 0x85 2 r hi rexW rexB
  | 0x83 =>
      match parseRM r 2 rexB with
      | some p =>
          match binopOfExt p.regBits with
          | some bop =>
              if p.modBits = 3 then
                some (.binopRI bop .z64 p.rm.regOf (imm8 r (2 + p.len)), 3 + p.len)
              else none
          | none => none
      | none => none
  | 0x81 =>
      match parseRM r 2 rexB with
      | some p =>
          match binopOfExt p.regBits with
          | some bop =>
              if p.modBits = 3 then
                some (.binopRI bop .z64 p.rm.regOf (imm32 r (2 + p.len)), 6 + p.len)
              else none
          | none => none
      | none => none
  | 0xC1 =>
      match parseRM r 2 rexB with
      | some p =>
          match shiftOfExt p.regBits with
          | some sh =>
              if p.modBits = 3 then
                some (.binopRI sh .z64 p.rm.regOf (imm8 r (2 + p.len)), 3 + p.len)
              else none
          | none => none
      | none => none
  | 0xD1 =>
      match parseRM r 2 rexB with
      | some p =>
          match shiftOfExt p.regBits with
          | some sh =>
              if p.modBits = 3 then some (.binopRI sh .z64 p.rm.regOf 1, 2 + p.len)
              else none
          | none => none
      | none => none
  | 0xD3 =>
      match parseRM r 2 rexB with
      | some p =>
          match shiftOfExt p.regBits with
          | some sh =>
              if p.modBits = 3 then some (.binopRR sh .z64 p.rm.regOf 1, 2 + p.len)
              else none
          | none => none
      | none => none
  | 0xF7 =>
      match parseRM r 2 rexB with
      | some p =>
          if p.modBits = 3 then
            if p.regBits = 0 then
              some (.binopRI .ztest .z64 p.rm.regOf (imm32 r (2 + p.len)), 6 + p.len)
            else
              match group3OfExt p.regBits p.rm.regOf with
              | some insn => some (insn, 2 + p.len)
              | none => none
          else none
      | none => none
  | 0xFF =>
      match parseRM r 2 rexB with
      | some p =>
          if p.modBits = 3 then
            match group5OfExt p.regBits p.rm.regOf with
            | some insn => some (insn, 2 + p.len)
            | none => none
          else none
      | none => none
  | 0x8D =>
      match parseRM r 2 rexB with
      | some p =>
          match p.rm with
          | .zm none .ripBase disp => some (.lea .z64 (hi + p.regBits) disp, 2 + p.len)
          | _ => none
      | none => none
  | 0xB8 => movImm 0 r rexB rexW
  | 0xB9 => movImm 1 r rexB rexW
  | 0xBA => movImm 2 r rexB rexW
  | 0xBB => movImm 3 r rexB rexW
  | 0xBC => movImm 4 r rexB rexW
  | 0xBD => movImm 5 r rexB rexW
  | 0xBE => movImm 6 r rexB rexW
  | 0xBF => movImm 7 r rexB rexW
  | 0x0F =>
      let b2 := (r 2).toNat
      if 0x80 ≤ b2 && b2 ≤ 0x8F then
        -- A REX prefix precedes the two-byte opcode, so the instruction is
        -- seven bytes: the prefix, `0F`, the opcode and the four-byte
        -- immediate.  The emitted subset never puts a REX prefix before a
        -- conditional jump, so this arm is unreachable for compiled code.
        match condOfCode (b2 - 0x80) with
        | some cond => some (.jcc cond (imm32 r 3), 7)
        | none => none
      else if 0x90 ≤ b2 && b2 ≤ 0x9F then
        match parseRM r 3 rexB with
        | some p =>
            match condOfCode (b2 - 0x90) with
            | some cond =>
                if p.modBits = 3 then some (.setcc cond true p.rm.regOf, 3 + p.len)
                else none
            | none => none
        | none => none
      else if b2 = 0xB6 then
        match parseRM r 3 rexB with
        | some p =>
            match baseOfRM p.rm with
            | some (base, disp) =>
                some (.movzxRM (.z8 true) .z64 (hi + p.regBits) base disp, 3 + p.len)
            | none => none
        | none => none
      else if b2 = 0xB7 then
        match parseRM r 3 rexB with
        | some p =>
            match baseOfRM p.rm with
            | some (base, disp) =>
                some (.movzxRM .z16 .z64 (hi + p.regBits) base disp, 3 + p.len)
            | none => none
        | none => none
      else none
  | _ => none

/-- Decode one instruction whose first byte is not a REX prefix. -/
def decodeNoRex (r : Nat → BitVec 8) : Option (X64Insn × Nat) :=
  let b0 := (r 0).toNat
  match b0 with
  | 0x88 =>
      match parseRM r 1 false with
      | some p =>
          if p.modBits = 3 then some (.movRR (.z8 false) p.rm.regOf p.regBits, 1 + p.len)
          else
            match baseOfRM p.rm with
            | some (base, disp) => some (.movMR (.z8 false) p.regBits base disp, 1 + p.len)
            | none => none
      | none => none
  | 0x89 =>
      match parseRM r 1 false with
      | some p =>
          if p.modBits = 3 then some (.movRR .z32 p.rm.regOf p.regBits, 1 + p.len)
          else
            match baseOfRM p.rm with
            | some (base, disp) => some (.movMR .z32 p.regBits base disp, 1 + p.len)
            | none => none
      | none => none
  | 0x8B =>
      match parseRM r 1 false with
      | some p =>
          if p.modBits = 3 then none
          else
            match baseOfRM p.rm with
            | some (base, disp) => some (.movRM .z32 p.regBits base disp, 1 + p.len)
            | none => none
      | none => none
  | 0x01 => binopReg 0x01 1 r 0 false false
  | 0x09 => binopReg 0x09 1 r 0 false false
  | 0x11 => binopReg 0x11 1 r 0 false false
  | 0x19 => binopReg 0x19 1 r 0 false false
  | 0x21 => binopReg 0x21 1 r 0 false false
  | 0x29 => binopReg 0x29 1 r 0 false false
  | 0x31 => binopReg 0x31 1 r 0 false false
  | 0x39 => binopReg 0x39 1 r 0 false false
  | 0x85 => binopReg 0x85 1 r 0 false false
  | 0x90 => some (.nop 1, 1)
  | 0xF5 => some (.cmc, 1)
  | 0xE9 => some (.jcc .zAlways (imm32 r 1), 5)
  | 0x7A => some (.jcc .zP (imm8 r 1), 2)
  | 0x05 => some (.binopRI .zadd .z64 0 (imm32 r 1), 5)
  | 0x0D => some (.binopRI .zor .z64 0 (imm32 r 1), 5)
  | 0x15 => some (.binopRI .zadc .z64 0 (imm32 r 1), 5)
  | 0x1D => some (.binopRI .zsbb .z64 0 (imm32 r 1), 5)
  | 0x25 => some (.binopRI .zand .z64 0 (imm32 r 1), 5)
  | 0x2D => some (.binopRI .zsub .z64 0 (imm32 r 1), 5)
  | 0x35 => some (.binopRI .zxor .z64 0 (imm32 r 1), 5)
  | 0x3D => some (.binopRI .zcmp .z64 0 (imm32 r 1), 5)
  | 0xA9 => some (.binopRI .ztest .z64 0 (imm32 r 1), 5)
  | 0xB8 => some (.movRI .z32 0 (imm32 r 1), 5)
  | 0xB9 => some (.movRI .z32 1 (imm32 r 1), 5)
  | 0xBA => some (.movRI .z32 2 (imm32 r 1), 5)
  | 0xBB => some (.movRI .z32 3 (imm32 r 1), 5)
  | 0xBC => some (.movRI .z32 4 (imm32 r 1), 5)
  | 0xBD => some (.movRI .z32 5 (imm32 r 1), 5)
  | 0xBE => some (.movRI .z32 6 (imm32 r 1), 5)
  | 0xBF => some (.movRI .z32 7 (imm32 r 1), 5)
  | 0xFF =>
      match parseRM r 1 false with
      | some p =>
          if p.modBits = 3 then
            match group5OfExt p.regBits p.rm.regOf with
            | some insn => some (insn, 1 + p.len)
            | none => none
          else none
      | none => none
  | 0x0F =>
      let b1 := (r 1).toNat
      if 0x80 ≤ b1 && b1 ≤ 0x8F then
        match condOfCode (b1 - 0x80) with
        | some cond => some (.jcc cond (imm32 r 2), 6)
        | none => none
      else if 0x90 ≤ b1 && b1 ≤ 0x9F then
        match parseRM r 2 false with
        | some p =>
            match condOfCode (b1 - 0x90) with
            | some cond =>
                if p.modBits = 3 then some (.setcc cond false p.rm.regOf, 2 + p.len)
                else none
            | none => none
        | none => none
      else if b1 = 0xB6 then
        match parseRM r 2 false with
        | some p =>
            match baseOfRM p.rm with
            | some (base, disp) => some (.movzxRM (.z8 true) .z64 p.regBits base disp, 2 + p.len)
            | none => none
        | none => none
      else if b1 = 0xB7 then
        match parseRM r 2 false with
        | some p =>
            match baseOfRM p.rm with
            | some (base, disp) => some (.movzxRM .z16 .z64 p.regBits base disp, 2 + p.len)
            | none => none
        | none => none
      else none
  | 0x66 =>
      let b1 := (r 1).toNat
      if 0x40 ≤ b1 && b1 ≤ 0x4F then
        let rexW := b1 % 16 ≥ 8
        let rexR := b1 % 8 ≥ 4
        let rexB := b1 % 2 = 1
        let op := (r 2).toNat
        if op = 0x0F then decodeSSE r 3 0x66 true rexW rexR rexB
        else if op = 0x89 then
          match parseRM r 3 rexB with
          | some p =>
              let hi := if rexR then 8 else 0
              if p.modBits = 3 then some (.movRR .z16 p.rm.regOf (hi + p.regBits), 3 + p.len)
              else
                match baseOfRM p.rm with
                | some (base, disp) => some (.movMR .z16 (hi + p.regBits) base disp, 3 + p.len)
                | none => none
          | none => none
        else if op = 0x8B then
          match parseRM r 3 rexB with
          | some p =>
              let hi := if rexR then 8 else 0
              if p.modBits = 3 then none
              else
                match baseOfRM p.rm with
                | some (base, disp) => some (.movRM .z16 (hi + p.regBits) base disp, 3 + p.len)
                | none => none
          | none => none
        else none
      else if b1 = 0x0F then decodeSSE r 2 0x66 false false false false
      else if b1 = 0x89 then
        match parseRM r 2 false with
        | some p =>
            if p.modBits = 3 then some (.movRR .z16 p.rm.regOf p.regBits, 2 + p.len)
            else
              match baseOfRM p.rm with
              | some (base, disp) => some (.movMR .z16 p.regBits base disp, 2 + p.len)
              | none => none
        | none => none
      else if b1 = 0x8B then
        match parseRM r 2 false with
        | some p =>
            if p.modBits = 3 then none
            else
              match baseOfRM p.rm with
              | some (base, disp) => some (.movRM .z16 p.regBits base disp, 2 + p.len)
              | none => none
        | none => none
      else none
  | 0xF2 =>
      let b1 := (r 1).toNat
      if 0x40 ≤ b1 && b1 ≤ 0x4F then
        let rexW := b1 % 16 ≥ 8
        let rexR := b1 % 8 ≥ 4
        let rexB := b1 % 2 = 1
        if (r 2).toNat = 0x0F then decodeSSE r 3 0xF2 true rexW rexR rexB else none
      else if b1 = 0x0F then decodeSSE r 2 0xF2 false false false false
      else none
  | 0xF3 =>
      let b1 := (r 1).toNat
      if 0x40 ≤ b1 && b1 ≤ 0x4F then
        let rexW := b1 % 16 ≥ 8
        let rexR := b1 % 8 ≥ 4
        let rexB := b1 % 2 = 1
        if (r 2).toNat = 0x0F then decodeSSE r 3 0xF3 true rexW rexR rexB else none
      else if b1 = 0x0F then decodeSSE r 2 0xF3 false false false false
      else none
  | _ =>
      if 0x40 ≤ b0 && b0 ≤ 0x4F then
        let rexW := b0 % 16 ≥ 8
        let rexR := b0 % 8 ≥ 4
        let rexB := b0 % 2 = 1
        decodeRex r rexW rexR rexB
      else none

/-- The optional REX prefix: the offset of the opcode and the bits W, R, X and B.
Intel SDM vol. 2A, section 2.2.1 "REX Prefixes": `0100WRXB`. -/
def rexBits (r : Nat → BitVec 8) : Nat × Bool × Bool × Bool × Bool :=
  let b0 := (r 0).toNat
  if 0x40 ≤ b0 && b0 ≤ 0x4F then
    (1, b0 / 8 % 2 = 1, b0 / 4 % 2 = 1, b0 / 2 % 2 = 1, b0 % 2 = 1)
  else (0, false, false, false, false)

/-- The comparisons with memory and the store of an immediate, by opcode.  The
operand in memory is `[base+disp]`; `ext` is the three-bit `reg` field of ModRM,
`reg` the same field extended by REX.R, and `next` the offset after the operand.
Opcodes are from the Intel SDM, vol. 2A, "CMP—Compare Two Operands", and vol. 2B,
"MOV—Move".  REX.W does not change the operand size of the byte form, and REX.R
does not change an opcode extension (`/7`, `/0`), vol. 2A, section 2.2.1.2. -/
def memFormOfOpcode (r : Nat → BitVec 8) (opcode : Nat) (rexW : Bool) (ext reg base : Nat)
    (disp : BitVec 64) (next : Nat) : Option (X64Insn × Nat) :=
  match opcode with
  -- `REX.W + 3B /r   CMP r64, r/m64`
  | 0x3B => if rexW then some (.cmpRM64 reg base disp, next) else none
  -- `REX.W + 39 /r   CMP r/m64, r64`
  | 0x39 => if rexW then some (.cmpMR64 base disp reg, next) else none
  -- `80 /7 ib   CMP r/m8, imm8`
  | 0x80 => if ext = 7 then some (.cmpMI8 base disp (imm8 r next), next + 1) else none
  -- `REX.W + C7 /0 id   MOV r/m64, imm32`
  | 0xC7 =>
      if rexW then
        if ext = 0 then some (.movMI64 base disp (imm32 r next), next + 4) else none
      else none
  | _ => none

/-- Decode a comparison with memory or a store of an immediate: an optional REX
prefix, the opcode, and an operand `[base+disp]`.  A register operand, a
RIP-relative one, an index register and REX.X are rejected, and so is a SIB byte
with `mod = 0` and base 5: that operand has no base register (Intel SDM vol. 2A,
section 2.1.5, table 2-3), while `parseRM` reads RBP or R13 there. -/
def decodeMemForm (r : Nat → BitVec 8) : Option (X64Insn × Nat) :=
  let (off, rexW, rexR, rexX, rexB) := rexBits r
  if rexX then none
  else
    match parseRM r (off + 1) rexB with
    | some p =>
        match baseOfRM p.rm with
        | some (base, disp) =>
            if p.modBits = 0 ∧ base % 8 = 5 then none
            else
              memFormOfOpcode r (r off).toNat rexW p.regBits
                ((if rexR then 8 else 0) + p.regBits) base disp (off + 1 + p.len)
        | none => none
    | none => none

/-- The operand `[base + index * 2 ^ scale + disp]` at byte offset `off`: the pair
`(scale, index)`, the base register, the displacement and the number of bytes.  Intel SDM vol. 2A,
section 2.1.5, tables 2-2 and 2-3: a SIB byte `ss index base` follows a ModRM byte with `rm = 4`
and `mod ≠ 3`, and `mod` gives the size of the displacement; section 2.2.1.2: REX.X extends
`index` and REX.B extends `base`.  An operand without base register (`mod = 0`, base 5) is
rejected, and so is every index field 4.  Without REX.X it means no index; with REX.X it is R12,
which the compiler does not use as an index and which `parseRM` does not tell from no index. -/
def parseIndexed (r : Nat → BitVec 8) (off : Nat) (rexX rexB : Bool) :
    Option ((Nat × Nat) × Nat × BitVec 64 × Nat) :=
  let m := (r off).toNat
  let sib := (r (off + 1)).toNat
  let index := (sib / 64, (if rexX then 8 else 0) + sib / 8 % 8)
  let base := (if rexB then 8 else 0) + sib % 8
  if m % 8 ≠ 4 ∨ sib / 8 % 8 = 4 then none
  else if m / 64 = 0 then if sib % 8 = 5 then none else some (index, base, 0, 2)
  else if m / 64 = 1 then some (index, base, imm8 r (off + 2), 3)
  else if m / 64 = 2 then some (index, base, imm32 r (off + 2), 6)
  else none

/-- The 32-bit moves and `lea` by opcode; `reg` is the `reg` field of ModRM extended by REX.R.  Opcodes are
from the Intel SDM, vol. 2B, "MOV—Move", and vol. 2A, "LEA—Load Effective Address". -/
def addrOpOfOpcode (opcode : Nat) (rexW : Bool) (reg : Nat) : Option X64AddrOp :=
  match opcode with
  -- `8B /r   MOV r32, r/m32`
  | 0x8B => if rexW then none else some (.load32 reg)
  -- `89 /r   MOV r/m32, r32`
  | 0x89 => if rexW then none else some (.store32 reg)
  -- `REX.W + 8D /r   LEA r64, m`
  | 0x8D => if rexW then some (.lea reg) else none
  | _ => none

/-- Decode a 32-bit move or `lea` with an index register, and `lea` with a base register only. -/
def decodeAddrForm (r : Nat → BitVec 8) : Option (X64Insn × Nat) :=
  let (off, rexW, rexR, rexX, rexB) := rexBits r
  match addrOpOfOpcode (r off).toNat rexW
      ((if rexR then 8 else 0) + (r (off + 1)).toNat / 8 % 8) with
  | none => none
  | some op =>
      match parseIndexed r (off + 1) rexX rexB with
      | some (index, base, disp, len) => some (.addr op (some index) base disp, off + 1 + len)
      | none =>
          match op, parseRM r (off + 1) rexB with
          | .lea dst, some p =>
              match baseOfRM p.rm with
              | some (base, disp) =>
                  if rexX then none
                  else some (.addr (.lea dst) none base disp, off + 1 + p.len)
              | none => none
          | _, _ => none

/-- Decode one instruction from a byte reader, without the checks of `decode`.  The
forms of `decodeMemForm` are tried only where `decodeNoRex` rejects, and those of
`decodeAddrForm` only where both reject. -/
def decodeForm (r : Nat → BitVec 8) : Option (X64Insn × Nat) :=
  match decodeNoRex r with
  | some result => some result
  | none =>
      match decodeMemForm r with
      | some result => some result
      | none => decodeAddrForm r

/-- The byte registers 4 to 7 are AH, CH, DH and BH without a REX prefix and SPL, BPL, SIL
and DIL with one (Intel SDM vol. 2A, section 2.2.1.2 and table 3-1).  `execInsn` has only the
second reading. -/
def byteRegOk (haveRex : Bool) (reg : Nat) : Bool := haveRex || reg < 4

/-- Instructions with a clause in `execInsn` that agrees with the processor.  This rejects
arithmetic with 32, 16 and 8 bits, for which `execInsn` computes the flags of 64 bits, except
`xor` of a 32-bit register with itself, and the registers AH, CH, DH and BH. -/
def isModelled : X64Insn → Bool
  | .binopRR _ .z64 _ _ => true
  | .binopRR op .z32 dst src => op == .zxor && dst == src
  | .binopRR _ _ _ _ => false
  | .binopRI _ sz _ _ | .monop _ sz _ | .mul sz _ | .div sz _ => sz == .z64
  | .setcc _ haveRex dst => byteRegOk haveRex dst
  | .movRR (.z8 haveRex) dst src => byteRegOk haveRex dst && byteRegOk haveRex src
  | .movRI (.z8 haveRex) dst _ | .movRM (.z8 haveRex) dst _ _ => byteRegOk haveRex dst
  | .movMR (.z8 haveRex) src _ _ => byteRegOk haveRex src
  | _ => true

/-- Decode one instruction from a byte reader.  The result of `decodeForm` counts only if the
bytes are exactly those that the encoder writes for it, so an encoding that `decodeForm` reads
wrongly, or that the compiler does not use, is rejected. -/
def decode (r : Nat → BitVec 8) : Option (X64Insn × Nat) :=
  match decodeForm r with
  | some (i, len) =>
      if isModelled i ∧ encodeInsn i = (List.range len).map r then some (i, len) else none
  | none => none

/-- `decode` accepts nothing that `decodeForm` rejects, and reads the rest as `decodeForm` does. -/
theorem decodeForm_of_decode (r : Nat → BitVec 8) (x : X64Insn × Nat) (h : decode r = some x) :
    decodeForm r = some x := by
  unfold decode at h
  split at h
  · split at h
    · rw [← h]; assumption
    · simp at h
  · simp at h

/-- What `decode` accepts. -/
theorem decode_eq_some (r : Nat → BitVec 8) (i : X64Insn) (len : Nat) :
    decode r = some (i, len) ↔
      decodeForm r = some (i, len) ∧ isModelled i ∧ encodeInsn i = (List.range len).map r := by
  unfold decode
  constructor
  · intro h
    split at h
    · split at h
      · rename_i hc
        cases h
        exact ⟨by assumption, hc⟩
      · simp at h
    · simp at h
  · rintro ⟨h, hc⟩
    rw [h]
    exact ite_eq_left hc

end Flapjack.Compiler.Encoders.X64
