import Flapjack.Compiler.Backend.Semantics.ClosSem
import Flapjack.Misc.ListEl
namespace Flapjack.Compiler.Backend.ClosProps
open ClosSem
private instance lookupVarsValueInhabited : Nonempty Value := ⟨Value.number 0⟩
#synth Nonempty Value
example (x : List Value) (n : Nat) : Value := Flapjack.holEl n x
end Flapjack.Compiler.Backend.ClosProps
