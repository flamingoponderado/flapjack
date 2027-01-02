module

@[expose] public section

/-!
# Operands in memory

Instructions of `asm` and `labLang` that CakeML does not have: a conditional jump that
compares with memory, the store of an immediate, and addresses with an index. Only x86-64 accepts them
(`asmOkExact`). Flapjack extension, `docs/TURBO-OPTIMIZATIONS.md` items 19 and 20.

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

/-- The address `base + index * 2 ^ scale + offset`. The pair is `(scale, index)`. -/
structure AsmAddress where
  base : Nat
  index : Option (Nat × Nat)
  offset : Int
  deriving Repr, BEq, DecidableEq

/-- What an instruction does with an `AsmAddress`. -/
inductive AddressOp where
  /-- Load 32 bits, zero-extended. -/
  | load32 (register : Nat)
  /-- Store the lower 32 bits. -/
  | store32 (register : Nat)
  /-- Put the address into the register. -/
  | lea (register : Nat)
  deriving Repr, BEq, DecidableEq

def AddressOp.register : AddressOp → Nat
  | .load32 register | .store32 register | .lea register => register

/-- Instructions without a jump. -/
inductive AsmExt where
  /-- Store `value` as a word at `base + offset`. -/
  | storeImm (base : Nat) (offset value : Int)
  | address (operation : AddressOp) (address : AsmAddress)
  deriving Repr, BEq, DecidableEq

end Flapjack.Compiler.Encoders.Asm
