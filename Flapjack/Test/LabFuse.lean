module

public import Flapjack.Compiler.Backend.LabFuse
public import Flapjack.Compiler.Encoders.X64.Target
import all Flapjack.Compiler.Backend.LabFuse
import all Flapjack.Compiler.Backend.LabLang
import all Flapjack.Compiler.Encoders.Asm
import all Flapjack.Compiler.Encoders.X64.Target

@[expose] public section

/-! Two instructions become one with an operand in memory (`LabFuse`,
`docs/TURBO-OPTIMIZATIONS.md` item 19). -/
namespace Flapjack.Test.LabFuse
open Flapjack Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabFuse
open Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.X64

/-- The new lines, and the kind of the others. -/
private def view (code : List (Section (CodeLine 64))) :
    List (Option (HolCmp × MemCompare) × Option AsmExt × Nat) :=
  code.flatMap fun sec => sec.lines.map fun
    | .labAsm (.jumpCmpMem cmp operands _) _ _ _ => (some (cmp, operands), none, 0)
    | .asm (.asmi (.ext e)) _ _ => (none, some e, 0)
    | .asm (.asmi (.inst .skip)) _ _ => (none, none, 1)
    | .asm (.asmi (.inst (.const _ _))) _ _ => (none, none, 2)
    | .asm (.asmi (.inst (.mem _ _ _))) _ _ => (none, none, 3)
    | .labAsm (.jumpCmp _ _ _ _) _ _ _ => (none, none, 4)
    | _ => (none, none, 5)

private def lab (s l : Nat) : CodeLine 64 := .label s l 0
private def load (op : HolMemop) (r base : Nat) (offset : BitVec 64) : CodeLine 64 :=
  .asm (.asmi (.inst (.mem op r (.addr base offset)))) [] 0
private def branch (cmp : HolCmp) (r : Nat) (right : HolRegImm 64) (l : Nat) : CodeLine 64 :=
  .labAsm (.jumpCmp cmp r right (.lab 1 l)) 0 [] 0
private def const (r : Nat) (value : BitVec 64) : CodeLine 64 :=
  .asm (.asmi (.inst (.const r value))) [] 0
private def halt : CodeLine 64 := .labAsm .halt 0 [] 0
private def install : CodeLine 64 := .labAsm .install 0 [] 0

private def fused (lines : List (CodeLine 64)) := view (fuse x64Config [⟨1, lines⟩])
private def same (lines : List (CodeLine 64)) : Prop := fused lines = view [⟨1, lines⟩]
private instance (lines : List (CodeLine 64)) : Decidable (same lines) :=
  inferInstanceAs (Decidable (_ = _))

/-- Both sides of the jump write register 0 before they read it. -/
private def tail : List (CodeLine 64) := [const 0 1, lab 1 1, const 0 2, halt]

/-- A byte and a number; the signed comparison becomes the unsigned one. -/
example : fused ([load .load8 0 1 3, branch .less 0 (.imm 200) 1] ++ tail) =
    (some (.lower, .byteImm 1 3 200), none, 0) :: (none, none, 1) :: view [⟨1, tail⟩] := by
  decide +kernel

/-- A word on the left and on the right. -/
example : fused ([load .load 0 1 (-8), branch .less 0 (.reg 2) 1] ++ tail) =
    (some (.less, .memReg 1 (-8) 2), none, 0) :: (none, none, 1) :: view [⟨1, tail⟩] := by
  decide +kernel
example : fused ([load .load 0 1 (-8), branch .less 2 (.reg 0) 1] ++ tail) =
    (some (.less, .regMem 2 1 (-8)), none, 0) :: (none, none, 1) :: view [⟨1, tail⟩] := by
  decide +kernel

/-- The store of a number. -/
example : fused ([const 0 (-5), load .store 0 1 16] ++ tail) =
    (none, some (.storeImm 1 16 (-5)), 0) :: (none, none, 1) :: view [⟨1, tail⟩] := by
  decide +kernel

/-- The register is read after the jump, at its target, or nothing is known about it. -/
example : same [load .load 0 1 0, branch .equal 0 (.reg 2) 1, load .store 0 1 0, const 0 1, lab 1 1,
    const 0 2, halt] := by decide +kernel
example : same [load .load 0 1 0, branch .equal 0 (.reg 2) 1, const 0 1, lab 1 1,
    load .store 0 1 0, const 0 2, halt] := by decide +kernel
example : same [load .load 0 1 0, branch .equal 0 (.reg 2) 1, const 0 1, lab 1 1, halt] := by
  decide +kernel

/-- Not for a number of more than 8 or 32 bits, for `test`, for two lines that are not adjacent,
for a store through the register, and not in code that installs code. -/
example : same ([load .load8 0 1 0, branch .equal 0 (.imm 256) 1] ++ tail) := by decide +kernel
example : same ([const 0 0x80000000, load .store 0 1 0] ++ tail) := by decide +kernel
example : same ([load .load 0 1 0, branch .test 0 (.reg 2) 1] ++ tail) := by decide +kernel
example : same ([load .load 0 1 0, const 3 1, branch .equal 0 (.reg 2) 1] ++ tail) := by
  decide +kernel
example : same ([const 0 5, load .store 0 0 0] ++ tail) := by decide +kernel
example : same ([load .load 0 1 0, branch .equal 0 (.reg 2) 1] ++ tail ++ [install]) := by
  decide +kernel

/-- Not for a target that is not x86-64. -/
example : view (fuse { x64Config with isa := .riscv } [⟨1, [const 0 5, load .store 0 1 0] ++ tail⟩]) =
    view [⟨1, [const 0 5, load .store 0 1 0] ++ tail⟩] := by decide +kernel

/-- Nothing checks a claim but `checkClaims`: a wrong one is refused. -/
example : checkClaims (fun _ => 1) [⟨1, [lab 1 1, load .store 0 1 0, halt]⟩] = false := by
  decide +kernel

end Flapjack.Test.LabFuse
