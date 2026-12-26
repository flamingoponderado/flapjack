module

public import Flapjack.Pancake.Proofs.PanToTarget.CompileProgMax
public import Flapjack.Compiler.Backend.WordToWord.ExecutableCompile

@[expose] public section

/-! Callable native maximum-stack API. This Flapjack computation infrastructure
calls the tagged `compileProgMax` definition directly. It takes original native
declarations and configuration and computes both the compiler result and static
bound from actual lowering/frame results. Unknown remains none, independently of
compiler success. The bound uses the original stack-word units, with no byte
conversion or estimate for unknown graphs. No separately named HOL declaration
is claimed for the replacement. -/
namespace Flapjack.Pancake.Proofs.PanToTarget
open Flapjack Flapjack.Pancake.PanLang Flapjack.Compiler.Backend

def compileProgMaxExecutable {width : Nat} [NeZero width]
    {State Projection : Type}
    (config : Flapjack.Compiler.Backend.Backend.Config)
    (machine : MachineConfig width State Projection)
    (program : List (DeclHOL width)) :
    Option (List (BitVec 8) × List (BitVec width) ×
      Flapjack.Compiler.Backend.Backend.Config) × Option Nat :=
  compileProgMax config machine program

/-- Unconditional native source agreement; state and projection types remain
independent and no successful compiler or target evaluation is assumed. -/
theorem compileProgMaxExecutable_eq {width : Nat} [NeZero width]
    {State Projection : Type} (config : Backend.Config)
    (machine : MachineConfig width State Projection)
    (program : List (DeclHOL width)) :
    compileProgMaxExecutable config machine program = compileProgMax config machine program :=
  rfl

end Flapjack.Pancake.Proofs.PanToTarget
