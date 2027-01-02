module

public import Flapjack.Compiler.Encoders.X64.Machine.Execute

@[expose] public section

/-! The comparisons with memory and the store of an immediate, on the real processor.

No proof connects the clauses of `execInsn` with hardware.  For the forms of
`decodeMemForm`, this test does by examples: it takes encoded instructions, decodes them
with `decode`, computes the state after `execInsn`, and lets `scripts/x64/hardware/run.c`
run the same bytes on the processor from the same state.  All sixteen registers, the six
status flags, the page around the operand and the length of the instruction must agree.

There are two kinds of cases.  The first go through `encodeInsn`: every base register with
every other register and the displacements at the borders of their encodings, and operands
at the borders of their widths.  The others are random bytes that `decodeMemForm` accepts,
which reaches encodings that `encodeInsn` does not choose (REX bits without effect, a
displacement that is longer than necessary, any scale without an index).

The test needs x86-64 and a C compiler, and is skipped without them. -/
namespace Flapjack.Test.X64Hardware
open Flapjack Compiler.Encoders.X64

/-- `execInsn` on the forms of `decodeMemForm`, without the floating-point operations that
make `execInsn` noncomputable. -/
def execMemForm (insn : X64Insn) (s : X64State) : Option X64State :=
  match insn with
  | .cmpMI8 base disp imm =>
      some { s with flags := subFlags8 (s.mem (readReg s base + disp)) (imm.setWidth 8) }
  | .cmpRM64 reg base disp =>
      some { s with flags := subFlags (readReg s reg) (readMemN s 8 (readReg s base + disp)) }
  | .cmpMR64 base disp reg =>
      some { s with flags := subFlags (readMemN s 8 (readReg s base + disp)) (readReg s reg) }
  | .movMI64 base disp imm => some (writeMemN s 8 (readReg s base + disp) imm)
  | _ => none

/-- What the test computes is `execInsn`. -/
theorem execMemForm_eq (insn : X64Insn) (len : Nat) (s t : X64State)
    (h : execMemForm insn s = some t) : execInsn insn len s = t := by
  cases insn <;> simp only [execMemForm, Option.some.injEq, reduceCtorEq] at h
  all_goals (rw [← h]; rfl)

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

/-- The line for one instruction: the operand in memory starts with `operand`, and `reg`, if
it is not the base register, has the value `value`. -/
def caseLine (code : List (BitVec 8)) (operand : Nat) (value : Nat) :
    Rand (Except String String) := do
  let junk ← (List.range 8).mapM fun _ => below 256
  match decode (byteListReader (code ++ junk.map (BitVec.ofNat 8))) with
  | none => pure (.error s!"rejected by decode: {code.map (hexByte ·.toNat)}")
  | some (insn, len) =>
      if len ≠ code.length then pure (.error s!"wrong length: {code.map (hexByte ·.toNat)}")
      else
        let (reg, base, disp) := match insn with
          | .cmpMI8 base disp _ => (base, base, disp)
          | .cmpRM64 reg base disp => (reg, base, disp)
          | .cmpMR64 base disp reg => (reg, base, disp)
          | .movMI64 base disp _ => (base, base, disp)
          | _ => (0, 0, 0)
        let addr := page + (← below (4096 - window))
        let mut regs := #[]
        for _ in List.range 16 do regs := regs.push (BitVec.ofNat 64 (← value64))
        regs := regs.set! reg (BitVec.ofNat 64 value)
        regs := regs.set! base (BitVec.ofNat 64 (addr + place) - disp)
        let mut mem := #[]
        for k in List.range window do
          let b ← below 256
          mem := mem.push (BitVec.ofNat 8
            (if place ≤ k ∧ k < place + 8 then operand / 2 ^ (8 * (k - place)) else b))
        let f ← below 64
        let s : X64State :=
          { regs := fun r => regs.getD r 0
            pc := 0
            flags := { cf := f.testBit 0, pf := f.testBit 1, af := f.testBit 2,
                       zf := f.testBit 3, sf := f.testBit 4, of := f.testBit 5 }
            mem := fun a => if addr ≤ a.toNat then mem.getD (a.toNat - addr) 0xA5 else 0xA5
            memDomain := fun _ => True
            xmm := fun _ => 0
            failed := false }
        match execMemForm insn s with
        | none => pure (.error s!"another form: {code.map (hexByte ·.toNat)}")
        | some t =>
            pure (.ok s!"{"".intercalate (code.map (hexByte ·.toNat))} {hex addr} {
              showState addr s} {showState addr t}")

/-- The two comparisons of a register with memory. -/
def regForms (reg base disp : Nat) : List X64Insn :=
  [.cmpRM64 reg base (BitVec.ofNat 64 disp), .cmpMR64 base (BitVec.ofNat 64 disp) reg]

def signExtend8 (b : Nat) : BitVec 64 := (BitVec.ofNat 8 b).signExtend 64
def signExtend32 (b : Nat) : BitVec 64 := (BitVec.ofNat 32 b).signExtend 64

/-- Random bytes with one of the opcodes, kept when `decodeMemForm` accepts them. -/
def randomCode : Rand (Option (List (BitVec 8))) := do
  let rex ← below 20
  let opcode ← pick #[0x3B, 0x39, 0x80, 0xC7]
  let modrm ← below 256
  let modrm := if opcode = 0x80 then modrm ||| 0x38 else
    if opcode = 0xC7 then modrm &&& 0xC7 else modrm
  let rest ← (List.range 9).mapM fun _ => value8
  let bytes := (if rex < 16 then [0x40 + rex] else []) ++ [opcode, modrm] ++ rest
  let bytes := bytes.map (BitVec.ofNat 8)
  match decodeMemForm (byteListReader bytes) with
  | some (_, len) => pure (some (bytes.take len))
  | none => pure none

/-- All cases; `count` is the number of random encodings that are tried, and `full` asks for
all pairs of bytes in the byte comparison. -/
def allCases (count : Nat) (full : Bool) : Rand (Array (Except String String)) := do
  let mut out := #[]
  -- registers and displacements
  for base in List.range 16 do
    for disp in edges32 do
      for reg in List.range 16 do
        for insn in regForms reg base disp do
          out := out.push (← caseLine (encodeInsn insn) (← value64) (← value64))
      let d := BitVec.ofNat 64 disp
      let imm8 := signExtend8 (← value8)
      out := out.push (← caseLine (encodeInsn (.cmpMI8 base d imm8)) (← value64) 0)
      let imm32 := signExtend32 (← value64)
      out := out.push (← caseLine (encodeInsn (.movMI64 base d imm32)) (← value64) 0)
  -- values
  for a in edges64 do
    for b in edges64 do
      for insn in regForms (← pick #[0, 2, 7, 9, 15]) (← pick #[1, 4, 5, 12, 13]) (← pick edges32) do
        out := out.push (← caseLine (encodeInsn insn) a b)
  for imm in edges32 do
    let insn := X64Insn.movMI64 (← below 16) (BitVec.ofNat 64 (← pick edges32)) (BitVec.ofNat 64 imm)
    out := out.push (← caseLine (encodeInsn insn) (← next) 0)
  let allBytes := if full then Array.range 256 else edges8
  for a in allBytes do
    for b in allBytes do
      let insn := X64Insn.cmpMI8 (← below 16) (BitVec.ofNat 64 (← pick edges32)) (signExtend8 b)
      out := out.push (← caseLine (encodeInsn insn) (a + 256 * (← next)) 0)
  -- encodings
  for _ in List.range count do
    match ← randomCode with
    | some code => out := out.push (← caseLine code (← value64) (← value64))
    | none => pure ()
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
        some <$> IO.Process.output { cmd := "cc", args := #["-O1", "-o", exe, "scripts/x64/hardware/run.c"] }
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
