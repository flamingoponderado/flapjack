module

public import Flapjack.Compiler.Backend.LabProps.CodeSafety
public import Flapjack.Compiler.Backend.LabLang.HOL
public import Flapjack.Compiler.Backend.LabToTarget.CodeSimilar
public import Flapjack.Compiler.Backend.LabToTarget.CodeSimilar.CodeSafety
public import Flapjack.Compiler.Backend.LabToTarget.CodeSimilar.Encoding
public import Flapjack.Compiler.Backend.LabToTarget.ComputedLabelPreservation
public import Flapjack.Compiler.Backend.LabToTarget.CodeSimilar.LabelUpdates
public import Flapjack.Compiler.Backend.LabToTarget.CodeSimilar.Padding
public import Flapjack.Compiler.Backend.LabToTarget.Encoding
public import Flapjack.Compiler.Backend.LabToTarget.Padding
public import Flapjack.Compiler.Backend.LabToTarget.SecondPass

@[expose] public section

/-! backendProofScript.sml: shared-memory-instruction exclusion is preserved by
the lab_to_target code rewrites (`pad_code`, `enc_sec_list`, `upd_lab_len`). -/
namespace Flapjack.Compiler.Backend.BackendProof

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend.LabLang
open Flapjack.Compiler.Backend.LabToTarget Flapjack.Compiler.Backend.LabProps
open Flapjack.Basis.Pure.MlString

/-- HOL `pad_code_no_share_mem_inst` (`backendProofScript.sml:3419-3428`):
    padding a section list keeps its shared-memory-instruction exclusion. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "pad_code_no_share_mem_inst"
  (words_as_type_indexed_bitvec)]
theorem padCode_noShareMemInst {width : Nat} [NeZero width]
    (secList : List (Section (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))))
    (nop : List (BitVec 8))
    (h : noShareMemInst secList) :
    noShareMemInst (padCode nop secList) :=
  codeSimilar_noShareMem secList (padCode nop secList)
    ⟨codeSimilar_padCode secList secList nop (codeSimilar_refl secList), h⟩

/-- HOL `enc_sec_list_no_share_mem_inst` (`backendProofScript.sml:3430-3439`):
    encoding a section list keeps its shared-memory-instruction exclusion. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "enc_sec_list_no_share_mem_inst"
  (words_as_type_indexed_bitvec)]
theorem encSecList_noShareMemInst {width : Nat} [NeZero width]
    (code : List (Section (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))))
    (enc : HolAsm width → List (BitVec 8))
    (h : noShareMemInst code) :
    noShareMemInst (encSecList enc code) :=
  codeSimilar_noShareMem code (encSecList enc code)
    ⟨codeSimilar_sym (encSecList enc code) code
        ((codeSimilar_encSecList code code enc).mpr (codeSimilar_refl code)), h⟩

/-- HOL `enc_secs_again_no_share_mem_inst` (`backendProofScript.sml:3441-3451`):
    re-encoding keeps shared-memory-instruction exclusion. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "enc_secs_again_no_share_mem_inst"
  (words_as_type_indexed_bitvec)]
theorem encSecsAgain_noShareMemInst {width : Nat} [NeZero width] (done : Bool)
    (pos : Nat) (labs : Spt (Spt Nat)) (ffis : List HolFfiName)
    (enc : HolAsm width → List (BitVec 8))
    (secList code : List (Section (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))))
    (h : encSecsAgain pos labs ffis enc secList = (code, done) ∧ noShareMemInst secList) :
    noShareMemInst code :=
  codeSimilar_noShareMem secList code
    ⟨encSecsAgain_implies_similar pos labs ffis enc secList code done h.1, h.2⟩

/-- HOL `upd_lab_len_no_share_mem_inst` (`backendProofScript.sml:3453-3463`):
    updating label lengths keeps shared-memory-instruction exclusion. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "upd_lab_len_no_share_mem_inst"
  (words_as_type_indexed_bitvec)]
theorem updLabLen_noShareMemInst {width : Nat} [NeZero width] (pos : Nat)
    (secList : List (Section (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))))
    (h : noShareMemInst secList) :
    noShareMemInst (updLabLen pos secList) :=
  codeSimilar_noShareMem secList (updLabLen pos secList)
    ⟨codeSimilar_sym (updLabLen pos secList) secList
        ((codeSimilar_updLabLen secList pos secList).mpr (codeSimilar_refl secList)), h⟩

end Flapjack.Compiler.Backend.BackendProof
