module

public import Flapjack.Compiler.Backend.ClosLang.Syntax

@[expose] public section

/-! Extract the incremental compilation entry location from the first expression. -/
namespace Flapjack.Compiler.Backend.ClosToBvl

/-- Executable kernel-checked replacement for the source entry extraction:
only a nonnegative integer constant at the head supplies a location. Production
calls `extractNameSource` and this replacement is installed by `@[csimp]`. -/
def extractName (xs : List ClosLang.Exp) : Nat × List ClosLang.Exp :=
  match xs with
  | (.op _ (.intOp (.const (.ofNat n))) []) :: rest =>
      (n, if rest.isEmpty then xs else rest)
  | _ => (0, xs)

end Flapjack.Compiler.Backend.ClosToBvl
