import Flapjack
open Flapjack
example {width : Nat} [NeZero width] (x : BitVec width) :
    holByteAligned (riscvByteAlignHOL x) = true := by
  simp only [riscvByteAlignHOL, holByteAligned, holAligned, holAlign_eq_shift]
  rw [BitVec.ushiftRight_shiftLeft]
  simp
