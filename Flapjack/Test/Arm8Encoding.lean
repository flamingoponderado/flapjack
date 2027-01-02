module

public import Flapjack.Compiler.Encoders.Arm8.Encode

@[expose] public section

/-! Concrete checks for ARMv8 instruction encodings that are not on the emitted
`arm8_ast` path, in particular the `ADRP` (`address true`) field geometry.  The
expected words are those of LLVM's assembler for the instruction in each
docstring.  The checks are kernel-checked by `decide`, with no native decision
procedure. -/

namespace Flapjack.Test.Arm8Encoding
open Flapjack.Compiler.Encoders.Arm8

/-- `adrp x0, #0x12345000` -/
theorem adrp_positive :
    encodeInsn32 (.address true 0x12345000 0) = some 0xB0091A20 := by decide

/-- `adrp x0, #-0x1000` -/
theorem adrp_negative :
    encodeInsn32 (.address true 0xFFFFFFFFFFFFF000 0) = some 0xF0FFFFE0 := by decide

/-- `adrp x0, #-0x100000000`, the smallest offset. -/
theorem adrp_bit32 :
    encodeInsn32 (.address true 0xFFFFFFFF00000000 0) = some 0x90800000 := by decide

theorem adrp_rejects_too_large :
    encodeInsn (.address true 0x100000000 0) = none := by decide

/-- `adr x0, #0x7ffff` -/
theorem adr_not_multiple_of_four :
    encodeInsn32 (.address false 0x7FFFF 0) = some 0x703FFFE0 := by decide

/-- `adrp x7, #0x12345000` -/
theorem adrp_nonzero_rd :
    encodeInsn32 (.address true 0x12345000 7) = some 0xB0091A27 := by decide

theorem adrp_rejects_unaligned :
    encodeInsn (.address true 0x12345001 0) = none := by decide

end Flapjack.Test.Arm8Encoding
