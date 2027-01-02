module

public import Flapjack.Compiler.Encoders.Arm8.L3.Executable.Composition
public import Flapjack.Compiler.Encoders.Arm8.L3.Executable.ConfigurationBridge

@[expose] public section

/-!
# The executed ARMv8 configuration is the L3 configuration

`flapjack-compile --target=arm8` runs the computable `Arm8.arm8Config`; the correctness theorems
are about `arm8ConfigL3`, the port of HOL's `arm8_config`. The encoders agree by `arm8Enc_eq`, the
immediate checks by `validImmediate_eq`, and the other fields are the same constants.

No HOL claim is introduced: the equation relates two Lean renderings of `arm8_config`.
-/

namespace Flapjack.Compiler.Encoders.Arm8.L3

open Flapjack Compiler.Encoders.Asm

/-- The executed configuration equals the L3 one (Flapjack-only; no HOL original). -/
theorem arm8Config_eq : Arm8.arm8Config = arm8ConfigL3 := by
  unfold Arm8.arm8Config arm8ConfigL3
  rw [show Arm8.arm8Enc = arm8Enc from funext arm8Enc_eq,
    show Arm8.validImmediate = arm8ValidImmediate from
      funext fun operator => funext (validImmediate_eq operator)]

end Flapjack.Compiler.Encoders.Arm8.L3
