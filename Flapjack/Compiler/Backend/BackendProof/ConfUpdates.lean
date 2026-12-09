module

public import Flapjack.Compiler.Backend.BackendProof.ConfigOk
public import Flapjack.Compiler.Backend.BackendProof.MachineInit

@[expose] public section

/-! backendProofScript.sml: `mc_init_ok_call_empty_ffi`, the `[simp]` fact that
updating the `call_empty_ffi` flag leaves `mc_init_ok` unchanged. -/
namespace Flapjack.Compiler.Backend.BackendProof
open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend.Backend

/-- Original `mc_init_ok_call_empty_ffi` (`backendProofScript.sml:161`):
`mc_init_ok` only reads `data_conf.be`, so updating `call_empty_ffi` leaves the
predicate unchanged; HOL states the equality of the two partial applications as
functions of `mc`. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml"
  "mc_init_ok_call_empty_ffi" 161
  (words_as_type_indexed_bitvec)]
theorem mcInitOk_callEmptyFfi_updated {width : Nat} [NeZero width] {state projection : Type}
    (asmConf : AsmConfigExact width) (cc : Flapjack.Compiler.Backend.Backend.Config)
    (x : Bool → Bool) :
    (mcInitOk asmConf
        { cc with dataConf :=
          { cc.dataConf with callEmptyFfi := x cc.dataConf.callEmptyFfi } }
        : MachineConfig width state projection → Prop) =
      (mcInitOk asmConf cc : MachineConfig width state projection → Prop) := by
  rfl

end Flapjack.Compiler.Backend.BackendProof
