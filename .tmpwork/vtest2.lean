import Flapjack.Compiler.Backend.Semantics.ClosSem
import Flapjack.Misc.ListEl
namespace Flapjack.Compiler.Backend.ClosProps
open ClosSem
private instance lookupVarsValueInhabited : Nonempty Value := ⟨Value.number 0⟩
example (x : List Value) : Nonempty Value := inferInstance
#check (show List Value from List.nil)
end Flapjack.Compiler.Backend.ClosProps
