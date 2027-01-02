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
open Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.X64 Flapjack.Basis.Pure.MlString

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

private def fused (lines : List (CodeLine 64)) := view (fuse x64Config 0 [⟨1, lines⟩])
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
example : view (fuse { x64Config with isa := .riscv } 0 [⟨1, [const 0 5, load .store 0 1 0] ++ tail⟩]) =
    view [⟨1, [const 0 5, load .store 0 1 0] ++ tail⟩] := by decide +kernel

/-- Nothing checks a claim but `checkClaims`: a wrong one is refused. -/
example : checkClaims ⟨fun _ => 1, 0, 0⟩ [⟨1, [lab 1 1, load .store 0 1 0, halt]⟩] = false := by
  decide +kernel

/-! The same over calls and returns, where the claims are for the whole program (item 21). -/

private def jump (s l : Nat) : CodeLine 64 := .labAsm (.jump (.lab s l)) 0 [] 0
private def address (r s l : Nat) : CodeLine 64 := .labAsm (.locValue r (.lab s l)) 0 [] 0
private def jumpReg (r : Nat) : CodeLine 64 := .asm (.asmi (.jumpReg r)) [] 0
private def ffi : CodeLine 64 := .labAsm (.callFFI (ofString "x")) 0 [] 0

/-- Register 10 has a number that goes to memory, then section 2 is called. -/
private def call (callee afterwards : List (CodeLine 64)) : List (Section (CodeLine 64)) :=
  [⟨1, [const 10 5, load .store 10 14 0, address 0 1 2, jump 2 0, lab 1 2] ++ afterwards⟩, ⟨2, callee⟩]

/-- The names of `stack_names` are the registers themselves, so 0 to 4 are for the FFI. -/
private def foreign : Dead := notForeign .ln
private def stores (foreign : Dead) (code : List (Section (CodeLine 64))) : Bool :=
  (view (fuse x64Config foreign code)).head? = some (none, some (.storeImm 14 0 5), 0)

example : foreign = 0xffe0 := by decide +kernel
example : stores foreign (call [const 3 1, jumpReg 0] [halt]) = true := by decide +kernel
/-- The called section reads the register, or the code after the return does. -/
example : stores foreign (call [load .store 10 1 0, jumpReg 0] [halt]) = false := by decide +kernel
example : stores foreign (call [const 3 1, jumpReg 0] [load .store 10 1 0, halt]) = false := by
  decide +kernel
/-- An FFI call goes to a label too. It does not read register 10, if that is known. -/
example : stores foreign (call [ffi] [halt]) = true := by decide +kernel
example : stores foreign (call [ffi] [load .store 10 1 0, halt]) = false := by decide +kernel
example : stores 0 (call [ffi] [halt]) = false := by decide +kernel
/-- A `Call` makes a code address that no `LocValue` names. -/
example : stores foreign (call [const 3 1, jumpReg 0] [.labAsm (.call (.lab 2 0)) 0 [] 0, halt]) =
    false := by decide +kernel
/-- A wrong claim for the start of a section and for the code addresses is refused. -/
example : checkClaims ⟨fun _ => 1, 0, 0⟩ [⟨1, [load .store 0 1 0, halt]⟩] = false := by decide +kernel
example : checkClaims ⟨fun _ => 0, 1, 0⟩ [⟨1, [address 3 1 1, lab 1 1, halt]⟩] = false := by
  decide +kernel

end Flapjack.Test.LabFuse
