module

public import Flapjack.Compiler.Backend.LabAddr
public import Flapjack.Compiler.Encoders.X64.Target
import all Flapjack.Compiler.Backend.LabAddr
import all Flapjack.Compiler.Backend.LabFuse
import all Flapjack.Compiler.Backend.LabLang
import all Flapjack.Compiler.Encoders.Asm
import all Flapjack.Compiler.Encoders.X64.Target

@[expose] public section

/-! The computation of an address becomes part of the instruction that uses it (`LabAddr`,
`docs/TURBO-OPTIMIZATIONS.md` item 20). -/
namespace Flapjack.Test.LabAddr
open Flapjack Flapjack.Compiler.Backend.LabLang
open Flapjack.Compiler.Backend.LabFuse (CodeLine skipLine)
open Flapjack.Compiler.Backend.LabAddr
open Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.X64

/-- What the instructions of the new code are. -/
inductive Seen where
  | skip | address (operation : AddressOp) (address : AsmAddress)
  | mem (operator : HolMemop) (register base : Nat) (offset : BitVec 64)
  | copy (to source : Nat) | add (to left right : Nat) | addImm (to left : Nat) (value : BitVec 64)
  | shift (to source : Nat) (count : BitVec 64) | other
  deriving DecidableEq

private def view (code : List (Section (CodeLine 64))) : List Seen :=
  code.flatMap fun sec => sec.lines.map fun
    | .asm (.asmi (.inst .skip)) _ _ => .skip
    | .asm (.asmi (.ext (.address operation address))) _ _ => .address operation address
    | .asm (.asmi (.inst (.mem op r (.addr base offset)))) _ _ => .mem op r base offset
    | .asm (.asmi (.inst (.arith (.binop .or r1 r2 (.reg _))))) _ _ => .copy r1 r2
    | .asm (.asmi (.inst (.arith (.binop .add r1 r2 (.reg r3))))) _ _ => .add r1 r2 r3
    | .asm (.asmi (.inst (.arith (.binop .add r1 r2 (.imm v))))) _ _ => .addImm r1 r2 v
    | .asm (.asmi (.inst (.arith (.shift .lsl r1 r2 (.imm v))))) _ _ => .shift r1 r2 v
    | _ => .other

private def inst (i : HolInst 64) : CodeLine 64 := .asm (.asmi (.inst i)) [] 0
private def mem (op : HolMemop) (r base : Nat) (offset : BitVec 64) : CodeLine 64 :=
  inst (.mem op r (.addr base offset))
private def copy (r1 r2 : Nat) : CodeLine 64 := inst (.arith (.binop .or r1 r2 (.reg r2)))
private def add (r1 r2 : Nat) : CodeLine 64 := inst (.arith (.binop .add r1 r1 (.reg r2)))
private def addImm (r1 : Nat) (v : BitVec 64) : CodeLine 64 := inst (.arith (.binop .add r1 r1 (.imm v)))
private def shift (r1 : Nat) (v : BitVec 64) : CodeLine 64 := inst (.arith (.shift .lsl r1 r1 (.imm v)))
private def const (r : Nat) (value : BitVec 64) : CodeLine 64 := inst (.const r value)
private def lab (l : Nat) : CodeLine 64 := .label 1 l 0
private def branch (r l : Nat) : CodeLine 64 :=
  .labAsm (.jumpCmp .equal r (.imm 0) (.lab 1 l)) 0 [] 0
private def halt : CodeLine 64 := .labAsm .halt 0 [] 0
private def install : CodeLine 64 := .labAsm .install 0 [] 0

private def folded (lines : List (CodeLine 64)) := view (fold x64Config 0 [⟨1, lines⟩])
private def same (lines : List (CodeLine 64)) : Prop := folded lines = view [⟨1, lines⟩]
private instance (lines : List (CodeLine 64)) : Decidable (same lines) :=
  inferInstanceAs (Decidable (_ = _))

/-- Register 0 is written before it is read. -/
private def tail : List (CodeLine 64) := [const 0 1, halt]
private def rest : List Seen := [.other, .other]

/-- `base + index * 4 + offset` in a load and a store of 32 bits. -/
example : folded ([copy 0 1, shift 0 2, add 0 2, mem .load32 3 0 8] ++ tail) =
    [.skip, .skip, .skip, .address (.load32 3) ⟨2, some (2, 1), 8⟩] ++ rest := by decide +kernel
example : folded ([copy 0 1, shift 0 2, add 0 2, mem .store32 3 0 (-8)] ++ tail) =
    [.skip, .skip, .skip, .address (.store32 3) ⟨2, some (2, 1), -8⟩] ++ rest := by decide +kernel
/-- The loaded register can be the one that had the address. -/
example : folded [shift 0 2, add 0 2, mem .load32 0 0 0, mem .store 0 2 0, halt] =
    [.skip, .skip, .address (.load32 0) ⟨2, some (2, 0), 0⟩, .mem .store 0 2 0, .other] := by
  decide +kernel

/-- A `lea`, if the register is used in another way. -/
example : folded [copy 0 1, add 0 2, mem .store 0 3 0, halt] =
    [.skip, .address (.lea 0) ⟨1, some (0, 2), 0⟩, .mem .store 0 3 0, .other] := by decide +kernel
/-- A load of 64 bits has no index, only an offset. -/
example : folded ([copy 0 1, addImm 0 16, mem .load 3 0 8] ++ tail) =
    [.skip, .skip, .mem .load 3 1 24] ++ rest := by decide +kernel
example : folded ([copy 0 1, add 0 2, mem .load 3 0 8] ++ tail) =
    [.skip, .address (.lea 0) ⟨1, some (0, 2), 0⟩, .mem .load 3 0 8] ++ rest := by decide +kernel

/-- RSP and R12 are no index; the two registers change their places. -/
example : folded ([copy 0 1, add 0 12, mem .load32 3 0 0] ++ tail) =
    [.skip, .skip, .address (.load32 3) ⟨12, some (0, 1), 0⟩] ++ rest := by decide +kernel
example : same ([copy 0 12, shift 0 2, add 0 2, mem .load32 3 0 0] ++ tail) ∨
    folded ([copy 0 12, shift 0 2, add 0 2, mem .load32 3 0 0] ++ tail) =
      [.copy 0 12, .skip, .skip, .address (.load32 3) ⟨2, some (2, 0), 0⟩] ++ rest := by decide +kernel

/-- Another instruction stands between, also a store: the load does not move. -/
example : folded ([shift 0 2, add 0 2, mem .store 4 5 0, mem .load32 3 0 0] ++ tail) =
    [.skip, .skip, .mem .store 4 5 0, .address (.load32 3) ⟨2, some (2, 0), 0⟩] ++ rest := by
  decide +kernel
/-- Not if it writes a register of the address, -/
example : folded ([shift 0 2, add 0 2, const 2 7, mem .load32 3 0 0] ++ tail) =
    [.skip, .address (.lea 0) ⟨2, some (2, 0), 0⟩, .other, .mem .load32 3 0 0] ++ rest ∨
    same ([shift 0 2, add 0 2, const 2 7, mem .load32 3 0 0] ++ tail) := by decide +kernel
/-- and not if the register is read where a branch goes. -/
example : same [shift 0 2, branch 3 1, mem .load32 3 0 0, const 0 1, halt, lab 1, mem .store 0 2 0,
    halt] := by decide +kernel
/-- Nothing stays postponed at a label. -/
example : same ([shift 0 2, lab 1, mem .load32 3 0 0] ++ tail) := by decide +kernel

/-- An offset of more than 32 bits, a shift by 4, and code that installs code. -/
example : folded ([copy 0 1, addImm 0 0x7FFFFFFF, mem .load 3 0 8] ++ tail) =
    [.skip, .address (.lea 0) ⟨1, none, 0x7FFFFFFF⟩, .mem .load 3 0 8] ++ rest := by decide +kernel
example : same ([shift 0 4, mem .load32 3 0 0] ++ tail) := by decide +kernel
example : same ([shift 0 2, add 0 2, mem .load32 3 0 8] ++ tail ++ [install]) := by decide +kernel

/-- Not for a target that is not x86-64. -/
example : view (fold { x64Config with isa := .riscv } 0
      [⟨1, [shift 0 2, add 0 2, mem .load32 3 0 8] ++ tail⟩]) =
    view [⟨1, [shift 0 2, add 0 2, mem .load32 3 0 8] ++ tail⟩] := by decide +kernel

/-- Nothing relies on the choice of what is postponed: a wrong one is refused. Here register 0 is
stored, and its value is postponed. -/
example : (applyLines x64Config ⟨fun _ => 0, 0, 0⟩ [] [true]
    (annotate ⟨fun _ => 0, 0, 0⟩ [shift 0 2, mem .store 0 2 0, halt])).isNone := by decide +kernel

end Flapjack.Test.LabAddr
