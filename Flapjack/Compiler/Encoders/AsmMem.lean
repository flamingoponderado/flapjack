module

@[expose] public section

/-!
# Operands in memory

Instructions of `asm` and `labLang` that CakeML does not have: a conditional jump that
compares with memory, and the store of an immediate. Only x86-64 accepts them
(`asmOkExact`). Flapjack extension, `docs/TURBO-OPTIMIZATIONS.md` item 19.

Offsets and values are integers, so that `labLang$asm_with_lab` keeps its type parameters.
-/

namespace Flapjack.Compiler.Encoders.Asm

/-- The two sides of a comparison, left and right. One is in memory at `base + offset`. -/
inductive MemCompare where
  /-- A byte of memory, zero-extended, and a number. -/
  | byteImm (base : Nat) (offset : Int) (value : Nat)
  /-- A word of memory and a register. -/
  | memReg (base : Nat) (offset : Int) (register : Nat)
  /-- A register and a word of memory. -/
  | regMem (register base : Nat) (offset : Int)
  deriving Repr, BEq, DecidableEq

/-- Instructions without a jump. -/
inductive AsmExt where
  /-- Store `value` as a word at `base + offset`. -/
  | storeImm (base : Nat) (offset value : Int)
  deriving Repr, BEq, DecidableEq

end Flapjack.Compiler.Encoders.Asm
