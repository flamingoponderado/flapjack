module

public import Flapjack.Compiler.Backend.Semantics.BvlProps.ApplyEvents
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.BvlProps

example {C F : Type} (op : ClosLang.Op) (args : List BvlSem.Value)
    (state next : Flapjack.Compiler.Backend.BvlSem.State C F) (value : BvlSem.Value)
    (run : doApp op args state =
      (Result.val (value, next) : Result (BvlSem.Value × Flapjack.Compiler.Backend.BvlSem.State C F) BvlSem.Value)) :
    state.ffi.ioEvents <+: next.ffi.ioEvents := by
  grind [applyGlobal_ffi, applyBlock_ffi, applyMemory_ffi, applyNumeric_ffi,
    callFFIHOL_return_ioEvents_prefix, List.prefix_refl]

end Flapjack.Compiler.Backend.BvlProps
