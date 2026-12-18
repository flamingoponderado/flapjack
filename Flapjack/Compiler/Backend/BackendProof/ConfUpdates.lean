module

public import Flapjack.Compiler.Backend.BackendProof.ConfigOk
public import Flapjack.Compiler.Backend.BackendProof.MachineInit

@[expose] public section

/-! backendProofScript.sml: the `[simp]` facts that updating the
`call_empty_ffi` flag leaves `backend_config_ok` and `mc_init_ok` unchanged. -/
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

/-- Original `backend_config_ok_call_empty_ffi` (`backendProofScript.sml:103`):
`backend_config_ok` reads `data_conf` only through `conf_ok`/`shift_length` and
the feature flags, none of which mention `call_empty_ffi`. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml"
  "backend_config_ok_call_empty_ffi" 103
  (words_as_type_indexed_bitvec)]
theorem backendConfigOk_callEmptyFfi_updated {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (cc : Flapjack.Compiler.Backend.Backend.Config)
    (x : Bool → Bool) :
    (backendConfigOk asmConf
        { cc with dataConf :=
          { cc.dataConf with callEmptyFfi := x cc.dataConf.callEmptyFfi } } ↔
      backendConfigOk asmConf cc) := by
  simp [backendConfigOk, DataToWord.confOk, DataToWord.shiftLength,
    DataToWord.maxHeapLimit]

end Flapjack.Compiler.Backend.BackendProof
