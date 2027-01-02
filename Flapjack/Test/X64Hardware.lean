module

public import Flapjack.Compiler.Encoders.X64.Machine.Execute

@[expose] public section

/-! The machine model against the real processor.

No proof connects `decode` and `execInsn` with hardware.  For the integer instructions this test
does by examples: it takes encoded instructions, decodes them with `decode`, computes the state
after one step of the model, and lets `scripts/x64/hardware/run.c` run the same bytes on the
processor from the same state.  All sixteen registers, the status flags that the Intel SDM
defines for the instruction (`definedFlags`), the bytes around the operand in memory and the
address of the next instruction must agree.

There are two kinds of cases.  The first go through `encodeInsn`: every form that the compiler
emits, with all registers, and with operands, immediates and displacements at the borders of
their encodings.  The others are random bytes that `decode` accepts, which finds encodings that
the decoder should reject.

Left out are the floating-point instructions, which no Pancake program contains, the flags that
the manual leaves undefined, and states in which the model fails (a division by zero or with a
quotient of more than 64 bits).

The test needs x86-64 and a C compiler, and is skipped without them. -/
namespace Flapjack.Test.X64Hardware
open Flapjack Compiler.Encoders.X64

/-- `execInsn` on the integer instructions, without the floating-point operations that make
`execInsn` noncomputable. -/
def execInt (i : X64Insn) (len : Nat) (s : X64State) : X64State :=
  match i with
  | .sse _ => { s with failed := true }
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
  | .cmpMI8 base disp imm =>
      let a := s.mem (readReg s base + disp)
      { s with flags := subFlags8 a (imm.setWidth 8) }
  | .cmpRM64 reg base disp =>
      { s with flags := subFlags (readReg s reg) (readMemN s 8 (readReg s base + disp)) }
  | .cmpMR64 base disp reg =>
      { s with flags := subFlags (readMemN s 8 (readReg s base + disp)) (readReg s reg) }
  | .movMI64 base disp imm => writeMemN s 8 (readReg s base + disp) imm
  | .addr op index base disp => execAddrOp op (addrValue s index base disp) s

def isSSE : X64Insn → Bool
  | .sse _ => true
  | _ => false

/-- What the test computes is `execInsn`. -/
theorem execInt_eq (insn : X64Insn) (len : Nat) (s : X64State) (h : isSSE insn = false) :
    execInt insn len s = execInsn insn len s := by
  cases insn <;> first | rfl | simp [isSSE] at h

/-- One step, as `x64Next` after `decode`. -/
def stepInt (insn : X64Insn) (len : Nat) (s : X64State) : X64State :=
  let t := execInt insn len s
  match insn with
  | .jcc _ _ | .jmp _ => t
  | _ => { t with pc := s.pc + BitVec.ofNat 64 len }

/-- The positions of CF, PF, AF, ZF, SF and OF in RFLAGS, for those flags that are not undefined
after the instruction (Intel SDM vol. 2, "Flags Affected" of each instruction). -/
def definedFlags (insn : X64Insn) (s : X64State) : Nat :=
  let shift (op : ZBinopName) (count : Nat) : Nat :=
    let count := count % 64
    if count = 0 then 0x8D5
    else match op with
      | .zror | .zrol => if count = 1 then 0x8D5 else 0x0D5
      | _ => if count = 1 then 0x8C5 else 0x0C5
  let binop (op : ZBinopName) (b : BitVec 64) : Nat := match op with
    | .zand | .zor | .zxor | .ztest => 0x8C5
    | .zshl | .zshr | .zsar | .zror | .zrol => shift op b.toNat
    | _ => 0x8D5
  match insn with
  | .binopRI op _ _ imm => binop op imm
  | .binopRR op _ _ src => binop op (readReg s src)
  | .mul _ _ => 0x801
  | .div _ _ => 0
  | _ => 0x8D5

/-- The name of the form, for the summary. -/
def formName (insn : X64Insn) : String :=
  let size : ZSize → String
    | .z8 r => s!"8{if r then "rex" else ""}"
    | .z16 => "16"
    | .z32 => "32"
    | .z64 => "64"
  let op (name : Std.Format) := ((toString name).splitOn ".z").getLastD ""
  match insn with
  | .nop _ => "nop"
  | .movRR sz _ _ => s!"mov_rr_{size sz}"
  | .movRI sz _ _ => s!"mov_ri_{size sz}"
  | .movRM sz _ _ _ => s!"mov_rm_{size sz}"
  | .movMR sz _ _ _ => s!"mov_mr_{size sz}"
  | .movzxRM sz _ _ _ _ => s!"movzx_{size sz}"
  | .binopRI o sz _ _ => s!"{op (repr o)}_ri_{size sz}"
  | .binopRR o sz _ _ => s!"{op (repr o)}_rr_{size sz}"
  | .monop o sz _ => s!"{op (repr o)}_{size sz}"
  | .mul _ _ => "mul"
  | .div _ _ => "div"
  | .cmc => "cmc"
  | .setcc _ r _ => s!"setcc{if r then "_rex" else ""}"
  | .jcc _ _ => "jcc"
  | .jmp _ => "jmp"
  | .lea _ _ _ => "lea"
  | .sse _ => "sse"
  | .cmpMI8 _ _ _ => "cmp_mi_8"
  | .cmpRM64 _ _ _ => "cmp_rm_64"
  | .cmpMR64 _ _ _ => "cmp_mr_64"
  | .movMI64 _ _ _ => "mov_mi_64"
  | .addr op index _ _ =>
      let name := match op with
        | .load32 _ => "mov_rm_32"
        | .store32 _ => "mov_mr_32"
        | .lea _ => "lea_base"
      s!"{name}{if index.isSome then "_index" else ""}"

/-- A small generator (xorshift), so that every run has the same cases. -/
abbrev Rand := StateM UInt64

def next : Rand Nat := do
  let x ← get
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  set x
  pure (x * 0x2545F4914F6CDD1D).toNat

def below (n : Nat) : Rand Nat := do pure ((← next) / 2 ^ 11 % n)

def pick (values : Array Nat) : Rand Nat := do pure (values[← below values.size]!)

/-- Zero, one, all ones, and the sign borders of 8, 16, 32 and 64 bits. -/
def edges64 : Array Nat :=
  #[0, 1, 2, 0xF, 0x10, 0x7F, 0x80, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000,
    0xFFFFFFFF, 0x100000000, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 0x80000001,
    2 ^ 64 - 0x80000000, 2 ^ 64 - 0x81, 2 ^ 64 - 0x80, 2 ^ 64 - 2, 2 ^ 64 - 1]

def edges8 : Array Nat :=
  #[0, 1, 2, 0xF, 0x10, 0x11, 0x7E, 0x7F, 0x80, 0x81, 0xEF, 0xF0, 0xFE, 0xFF]

/-- Displacements and immediates at the borders of their encodings, in 64 bits. -/
def edges32 : Array Nat :=
  #[0, 1, 0x7F, 0x80, 0xFF, 0x100, 0x7FFFFFFF, 2 ^ 64 - 0x80000000, 2 ^ 64 - 0x81,
    2 ^ 64 - 0x80, 2 ^ 64 - 1]

def value64 : Rand Nat := do
  if (← below 2) = 0 then pick edges64 else next

def value8 : Rand Nat := do
  if (← below 2) = 0 then pick edges8 else below 256

/-- The page of the operands.  Its address is small, so that a base register with a large
displacement wraps around. -/
def page : Nat := 0x10000000

/-- The instructions are at this address and up to a page behind it, in the middle of 128 KB that
the processor may execute. -/
def codeBase : Nat := 0x20010000

/-- Bytes of memory that a case describes, and the place of the operand in them. -/
def window : Nat := 32
def place : Nat := 12

def hexByte (b : Nat) : String :=
  let digit (d : Nat) := "0123456789abcdef".toList.getD d '0'
  String.ofList [digit (b / 16 % 16), digit (b % 16)]

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The positions of the status flags in RFLAGS. -/
def flagsWord (f : X64Flags) : Nat :=
  (if f.cf then 1 else 0) + (if f.pf then 4 else 0) + (if f.af then 16 else 0) +
    (if f.zf then 64 else 0) + (if f.sf then 128 else 0) + (if f.of then 2048 else 0)

def showState (addr : Nat) (s : X64State) : String :=
  let regs := (List.range 16).map fun r => hex (s.regs r).toNat
  let mem := (List.range window).map fun k => hexByte (s.mem (BitVec.ofNat 64 (addr + k))).toNat
  s!"{hex (flagsWord s.flags)} {" ".intercalate regs} {"".intercalate mem}"

/-- The operand in memory: index register, base register and displacement. -/
def memOperand : X64Insn → Option (Option (Nat × Nat) × Nat × BitVec 64)
  | .movRM _ _ base disp | .movMR _ _ base disp | .movzxRM _ _ _ base disp
  | .cmpMI8 base disp _ | .cmpRM64 _ base disp | .cmpMR64 base disp _ | .movMI64 base disp _ =>
      some (none, base, disp)
  | .addr (.lea _) _ _ _ => none
  | .addr _ index base disp => some (index, base, disp)
  | _ => none

/-- The value of the base register for which the address of the operand is `target`.  If the index
is the same register, the value `x` has to solve `x + x * 2 ^ scale = target - disp`; that needs an
even right side for the scale 0. -/
def baseFor (index : Option (Nat × Nat)) (base : Nat) (disp : BitVec 64)
    (regs : Array (BitVec 64)) (target : BitVec 64) : BitVec 64 :=
  let t := target - disp
  match index with
  | none => t
  | some (scale, reg) =>
      if reg ≠ base then t - (regs.getD reg 0) <<< scale
      else match scale with
        | 0 => t >>> 1
        -- the inverses of 3, 5 and 9 modulo 2^64
        | 1 => t * 0xAAAAAAAAAAAAAAAB
        | 2 => t * 0xCCCCCCCCCCCCCCCD
        | _ => t * 0x8E38E38E38E38E39

/-- Put the values `a` and `b` in the registers of the operands, and `target` in that of a jump.
The high half of a dividend is made smaller than the divisor. -/
def setOperands (insn : X64Insn) (a b : Nat) (target : Nat) (regs : Array (BitVec 64)) :
    Array (BitVec 64) :=
  let set (r v : Nat) (regs : Array (BitVec 64)) := regs.set! (r % 16) (BitVec.ofNat 64 v)
  match insn with
  | .binopRR _ _ dst src => set dst a (set src b regs)
  | .binopRI _ _ dst _ | .monop _ _ dst | .movMR _ dst _ _ | .cmpRM64 dst _ _ | .cmpMR64 _ _ dst =>
      set dst a regs
  | .mul _ src => set 0 a (set src b regs)
  | .div _ src => set 0 a (set 2 ((regs.getD 2 0).toNat % (max b 1)) (set src b regs))
  | .jmp dst => set dst target regs
  | .addr (.store32 src) _ _ _ => set src a regs
  | _ => regs

/-- The line for one instruction whose registers have the values `a` and `b` and whose operand in
memory starts with `operand`.  `kind` is put before the name of the form.  None if the model
fails. -/
def caseLine (kind : String) (code : List (BitVec 8)) (a b operand : Nat) :
    Rand (Option (Except String String)) := do
  let text := code.map (hexByte ·.toNat)
  let junk ← (List.range 8).mapM fun _ => below 256
  match decode (byteListReader (code ++ junk.map (BitVec.ofNat 8))) with
  | none => pure (some (.error s!"rejected by decode: {text}"))
  | some (insn, len) =>
      if len ≠ code.length then pure (some (.error s!"wrong length: {text}"))
      else if isSSE insn then pure none
      else
        let addr := page + (← below (4096 - window - 1))
        let addr := match memOperand insn with
          | some (some (0, index), base, disp) =>
              if index = base then addr + (addr + place + disp.toNat) % 2 else addr
          | _ => addr
        let pc := codeBase + (← below 4096)
        let d := 64 + (← below 30000)
        let target := if (← below 2) = 0 then pc + d else pc - d
        let mut regs := #[]
        for _ in List.range 16 do regs := regs.push (BitVec.ofNat 64 (← value64))
        regs := setOperands insn a b target regs
        if let some (index, base, disp) := memOperand insn then
          regs := regs.set! (base % 16) (baseFor index base disp regs (BitVec.ofNat 64 (addr + place)))
        let mut mem := #[]
        for k in List.range window do
          let x ← below 256
          mem := mem.push (BitVec.ofNat 8
            (if place ≤ k ∧ k < place + 8 then operand / 2 ^ (8 * (k - place)) else x))
        let f ← below 64
        let s : X64State :=
          { regs := fun r => regs.getD r 0
            pc := BitVec.ofNat 64 pc
            flags := { cf := f.testBit 0, pf := f.testBit 1, af := f.testBit 2,
                       zf := f.testBit 3, sf := f.testBit 4, of := f.testBit 5 }
            mem := fun a => if addr ≤ a.toNat then mem.getD (a.toNat - addr) 0xA5 else 0xA5
            memDomain := fun _ => True
            xmm := fun _ => 0
            failed := false }
        let t := stepInt insn len s
        if t.failed then pure none
        else pure (some (.ok s!"{kind}{formName insn} {"".intercalate text} {hex pc} {hex addr} {
              showState addr s} {hex (definedFlags insn s)} {hex t.pc.toNat} {showState addr t}"))

def signExtend8 (b : Nat) : BitVec 64 := (BitVec.ofNat 8 b).signExtend 64
def signExtend32 (b : Nat) : BitVec 64 := (BitVec.ofNat 32 b).signExtend 64

/-- The arithmetic that the compiler emits, with `sbb` added, and the shifts. -/
def binops : List ZBinopName :=
  [.zadd, .zor, .zadc, .zsbb, .zand, .zsub, .zxor, .zcmp, .ztest]
def shifts : List ZBinopName := [.zshl, .zshr, .zsar, .zror]

/-- The forms with one operand in memory, which the compiler emits, for a register, a base register
and a displacement. -/
def memForms (reg base : Nat) (disp : BitVec 64) : List X64Insn :=
  [.movRM .z64 reg base disp, .movRM .z32 reg base disp, .movzxRM .z16 .z64 reg base disp,
   .movzxRM (.z8 true) .z64 reg base disp, .movMR .z64 reg base disp, .movMR .z32 reg base disp,
   .movMR .z16 reg base disp, .movMR (.z8 (decide (8 ≤ reg ∨ 8 ≤ base ∨ 3 < reg))) reg base disp,
   .cmpRM64 reg base disp, .cmpMR64 base disp reg]

/-- The forms with an index register, and `lea` without one. -/
def indexForms (reg scale index base : Nat) (disp : BitVec 64) : List X64Insn :=
  [.addr (.load32 reg) (some (scale, index)) base disp,
   .addr (.store32 reg) (some (scale, index)) base disp,
   .addr (.lea reg) (some (scale, index)) base disp, .addr (.lea reg) none base disp]

def conds : List ZCond :=
  [.zO, .zNO, .zB, .zNB, .zE, .zNE, .zNA, .zA, .zS, .zNS, .zP, .zNP, .zL, .zNL, .zNG, .zG]

/-- Displacement of a jump that stays in the executable memory and leaves room behind the
instruction. -/
def jumpDisp : Rand (BitVec 64) := do
  let d ← pick #[32, 127, 128, 255, 256, 32767, 20000]
  pure (if (← below 2) = 0 then BitVec.ofNat 64 d else BitVec.ofInt 64 (-(d : Int)))

/-- Random bytes, kept when `decode` accepts them and they are not a floating-point instruction. -/
def randomCode : Rand (Option (List (BitVec 8))) := do
  let rex ← below 20
  let opcode ← pick #[0x01, 0x09, 0x11, 0x19, 0x21, 0x29, 0x31, 0x39, 0x85, 0x05, 0x0D, 0x15, 0x1D,
    0x25, 0x2D, 0x35, 0x3D, 0xA9, 0x88, 0x89, 0x8B, 0x83, 0x81, 0xC1, 0xD1, 0xD3, 0xF7, 0xFF, 0x8D,
    0xB8, 0xBC, 0xBF, 0x90, 0xF5, 0xE9, 0x7A, 0x3B, 0x80, 0xC7, 0x0F80, 0x0F90, 0x0FB6, 0x0FB7]
  let low ← below 16
  let opcode := if opcode = 0x0F80 ∨ opcode = 0x0F90 then opcode + low else opcode
  let jump := opcode = 0xE9 ∨ opcode = 0x7A ∨ (0x0F80 ≤ opcode ∧ opcode ≤ 0x0F8F)
  let opcode := if 256 ≤ opcode then [opcode / 256, opcode % 256] else [opcode]
  let modrm ← if (← below 2) = 0 then below 256 else do pure (0xC0 + (← below 64))
  let rest ← (List.range 9).mapM fun _ => value8
  let d := (← jumpDisp).toNat
  let d8 := (32 + (← below 186)) % 256
  let tail := if opcode = [0x7A] then [d8]
    else if jump then (List.range 4).map fun k => d / 2 ^ (8 * k) % 256
    else modrm :: rest
  let bytes := (if (← below 8) = 0 then [0x66] else []) ++
    (if rex < 16 then [0x40 + rex] else []) ++ opcode ++ tail
  let bytes := bytes.map (BitVec.ofNat 8)
  match decode (byteListReader bytes) with
  | some (insn, len) => pure (if isSSE insn then none else some (bytes.take len))
  | none => pure none

/-- All cases.  `count` is the number of random encodings that are tried, and `full` asks for all
pairs of bytes in the byte comparison. -/
def allCases (count : Nat) (full : Bool) : Rand (Array (Except String String)) := do
  let mut out := #[]
  let mut insns : Array (X64Insn × Option (Nat × Nat)) := #[(.nop 1, none)]
  let all := List.range 16
  for dst in all do
    -- registers
    for src in all do
      insns := insns.push (.movRR .z64 dst src, none)
      for op in binops do insns := insns.push (.binopRR op .z64 dst src, none)
      for i in memForms dst src (BitVec.ofNat 64 (← pick edges32)) do insns := insns.push (i, none)
    for op in binops do
      for imm in edges32 do insns := insns.push (.binopRI op .z64 dst (BitVec.ofNat 64 imm), none)
    insns := insns.push (.binopRR .zxor .z32 dst dst, none)
    for op in shifts do
      for n in List.range 64 do
        if n ≠ 0 ∨ op = .zshl then
          insns := insns.push (.binopRI op .z64 dst (BitVec.ofNat 64 n), none)
      for n in [0, 1, 2, 31, 32, 33, 62, 63, 64, 65, 127, 128, 255, 2 ^ 32, 2 ^ 63] do
        if dst ≠ 1 then insns := insns.push (.binopRR op .z64 dst 1, some (← value64, n))
    for imm in edges64 do
      if imm < 2 ^ 31 then insns := insns.push (.movRI .z32 dst (BitVec.ofNat 64 imm), none)
      insns := insns.push (.movRI .z64 dst (BitVec.ofNat 64 imm), none)
      for op in [.znot, .zneg, .zinc, .zdec] do
        insns := insns.push (.monop op .z64 dst, some (imm, 0))
    for _ in List.range 20 do
      insns := insns ++ #[(.mul .z64 dst, none), (.div .z64 dst, none), (.jmp dst, none),
        (.lea .z64 dst (BitVec.ofNat 64 (← pick edges32)), none)]
      insns := insns.push (.lea .z64 dst (signExtend32 (← value64)), none)
    for disp in edges32 do
      let d := BitVec.ofNat 64 disp
      let reg ← below 16
      for i in memForms reg dst d do insns := insns.push (i, none)
      insns := insns.push (.cmpMI8 dst d (signExtend8 (← value8)), none)
      insns := insns.push (.movMI64 dst d (signExtend32 (← value64)), none)
  -- index registers; RSP cannot be one, and the decoder rejects R12
  for base in all do
    for index in all do
      if index % 8 ≠ 4 then
        for scale in List.range 4 do
          for i in indexForms (← below 16) scale index base (BitVec.ofNat 64 (← pick edges32)) do
            insns := insns.push (i, none)
  -- conditions, with all flags
  for cond in conds do
    for _ in List.range 400 do
      insns := insns.push (.setcc cond true (← below 16), none)
      if cond ≠ .zP then insns := insns.push (.jcc cond (← jumpDisp), none)
  for _ in List.range 40 do insns := insns ++ #[(.cmc, none), (.jcc .zAlways (← jumpDisp), none)]
  -- values
  for a in edges64 do
    for b in edges64 do
      let dst ← pick #[0, 2, 7, 9, 15]
      let src ← pick #[1, 4, 5, 12, 13]
      for op in binops do insns := insns.push (.binopRR op .z64 dst src, some (a, b))
      insns := insns ++ #[(.mul .z64 src, some (a, b)), (.div .z64 src, some (a, b)),
        (.cmpRM64 dst src (BitVec.ofNat 64 (← pick edges32)), some (a, b)),
        (.cmpMR64 src (BitVec.ofNat 64 (← pick edges32)) dst, some (a, b))]
  for imm in edges32 do
    insns := insns.push
      (.movMI64 (← below 16) (BitVec.ofNat 64 (← pick edges32)) (BitVec.ofNat 64 imm), none)
  let allBytes := if full then Array.range 256 else edges8
  for a in allBytes do
    for b in allBytes do
      insns := insns.push (.cmpMI8 (← below 16) (BitVec.ofNat 64 (← pick edges32)) (signExtend8 b),
        some (0, a + 256 * (← next)))
  for (insn, values) in insns do
    let (a, b) ← match values with
      | some v => pure v
      | none => do pure (← value64, ← value64)
    if let some c ← caseLine "" (encodeInsn insn) a b b then out := out.push c
  -- encodings
  for _ in List.range count do
    if let some code ← randomCode then
      if let some c ← caseLine "random:" code (← value64) (← value64) (← value64) then
        out := out.push c
  pure out

def run (count : Nat) (full : Bool) : IO Bool := do
  if !System.Platform.target.startsWith "x86_64" then
    IO.println "SKIP x86-64 hardware comparison: not an x86-64 machine"
    return true
  let cases : Array (Except String String) :=
    Id.run ((allCases count full).run' 0x9E3779B97F4A7C15)
  for c in cases do
    if let .error message := c then
      IO.eprintln s!"FAIL x86-64 hardware comparison: {message}"
      return false
  IO.FS.withTempDir fun dir => do
    let exe := (dir / "run").toString
    let compiled ← try
        some <$> IO.Process.output
          { cmd := "cc", args := #["-O1", "-o", exe, "scripts/x64/hardware/run.c"] }
      catch _ => pure none
    match compiled with
    | none =>
        IO.println "SKIP x86-64 hardware comparison: no C compiler"
        return true
    | some result =>
        if result.exitCode ≠ 0 then
          IO.eprintln s!"FAIL x86-64 hardware comparison: {result.stderr}"
          return false
        let text := String.join (cases.toList.map fun c => match c with
          | .ok line => line ++ "\n"
          | .error _ => "")
        let result ← IO.Process.output { cmd := exe } (some text)
        let passed := result.exitCode = 0
        IO.println s!"{if passed then "PASS" else "FAIL"} x86-64 hardware comparison: {
          result.stdout.trimAscii}{result.stderr}"
        return passed

def runChecks : IO Bool := run 20000 false

end Flapjack.Test.X64Hardware
