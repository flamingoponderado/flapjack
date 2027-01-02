module

@[expose] public section

/-!
# The shared `asm$memop` carrier

`Flapjack.WordMemOp` is the Lean mirror of HOL `asm$memop`
(`cakeml/compiler/encoders/asm/asmScript.sml:125-128`), tagged through the
alias `Flapjack.Compiler.Encoders.Asm.HolMemop`.  HOL's crepLang, loopLang and
wordLang all reuse this one datatype (their theories have `asm` as an
ancestor), so it lives in this dependency-free module and the Crep, Loop and
Word carriers all use it directly (no separate Crep/Loop `memop` datatype).

`loadU` is a Flapjack extension without a HOL counterpart: the whole word whose bytes
lie at the given address, which need not be aligned (little-endian targets; the encoder
accepts it on x86-64 only). As a shared-memory operation it is a second name of `load`.
-/

namespace Flapjack

inductive WordMemOp where
  | load
  | load8
  | load16
  | load32
  | store
  | store8
  | store16
  | store32
  | loadU
  deriving DecidableEq, Repr

/-- The instruction that carries a shared-memory operation: `loadU` is `load` there. -/
def WordMemOp.shared : WordMemOp → WordMemOp
  | .loadU => .load
  | op => op

end Flapjack
