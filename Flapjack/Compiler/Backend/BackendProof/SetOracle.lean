module

public import Flapjack.Compiler.Backend.BackendProof.ConfigOk
public import Flapjack.Compiler.Backend.BackendProof.MachineInit
public import Flapjack.Compiler.Backend.Backend.Progs
public import Flapjack.Misc.Sptree

@[expose] public section

/-! backendProofScript.sml: `set_oracle_simp`, the `[simp]` facts that replacing
the word-to-word colour oracle leaves the backend configuration checks and the
stack configuration unchanged. -/
namespace Flapjack.Compiler.Backend.BackendProof
open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend.Backend

/-- Original `set_oracle_simp` (`backendProofScript.sml:153`): replacing the
word-to-word colour oracle changes neither `backend_config_ok`, nor
`mc_init_ok`, nor `stack_conf`. HOL states the first conjunct as a Boolean
equality of the two predicates (rendered here as `↔`); the second compares the
two partial applications `mc_init_ok asm_conf c` as functions of
`mc :(α, β, γ) machine_config`, which is why HOL's proof needs `FUN_EQ_THM`. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "set_oracle_simp"
  (words_as_type_indexed_bitvec)]
theorem setOracle_simp {width : Nat} [NeZero width] {state projection : Type}
    (asmConf : AsmConfigExact width) (c : Flapjack.Compiler.Backend.Backend.Config)
    (oracle : List (Option (Spt Nat))) :
    (backendConfigOk asmConf (setOracle c oracle) ↔ backendConfigOk asmConf c) ∧
      (mcInitOk asmConf (setOracle c oracle) : MachineConfig width state projection → Prop) =
        (mcInitOk asmConf c : MachineConfig width state projection → Prop) ∧
      (setOracle c oracle).stackConf = c.stackConf := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    all_goals exact id
  · rfl
  · rfl

end Flapjack.Compiler.Backend.BackendProof
