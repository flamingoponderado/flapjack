import Flapjack.Compiler.Backend.Semantics.ClosSem
import Flapjack.Misc.ListEl
namespace Foo
open Flapjack.Compiler.Backend.ClosSem
#check (show Value from .number 0)
private instance : Nonempty Value := ⟨ClosSem.Value.number 0⟩
example (x : List Value) : Nonempty Value := inferInstance
example (x : List Value) : Value := Flapjack.holEl 0 x
end Foo
