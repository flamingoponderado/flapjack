module

public import Flapjack.Compiler.Backend.LabProps.LabelExtraction
public import Flapjack.Compiler.Backend.StackToLab.Proofs.CodeInstalled

@[expose] public section

/-! backendProofScript.sml: the section-number image of the extracted label
set. `sec_labels_ok_FST_code_labels_Section_num` is proved from
`get_code_labels_extract_labels` plus `sec_labels_ok_def`, and
`stack_labels_ok_FST_code_labels_Section_num` from `labels_ok_imp`. -/
namespace Flapjack.Compiler.Backend.BackendProof
open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Encoders.Asm
open Flapjack.Basis.Pure.MlString
open Flapjack.Compiler.Backend.LabProps Flapjack.Compiler.Backend.LabProps.LabelSets
open Flapjack.Compiler.Backend.StackToLab.Proofs.CodeInstalled

/-- Original `sec_labels_ok_FST_code_labels_Section_num`
(`backendProofScript.sml:1309`): under per-section label well-formedness the
first components of the code labels are exactly the section numbers. HOL
rewrites by `get_code_labels_extract_labels` and proves the two inclusions by
`prove_tac` and by `sec_labels_ok`/`MEM_FLAT`; the Lean proof reads the same
flattened membership and uses `memLabelOfExtractLabels` for the section
witness. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml"
  "sec_labels_ok_FST_code_labels_Section_num" 1309
  (words_as_type_indexed_bitvec)]
theorem secLabelsOk_fstGetCodeLabels_sectionNum {width : Nat} [NeZero width]
    (code : List (Section (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)))) :
    (∀ sec ∈ code, secLabelsOk sec) →
    (fun p : Nat × Nat => p.1) '' getCodeLabels code = {sectionNum sec | sec ∈ code} := by
  intro hok
  rw [getCodeLabelsExtractLabels code hok]
  ext n
  rw [Set.mem_image]
  constructor
  · rintro ⟨q, hq, hqn⟩
    rw [Set.mem_union] at hq
    rcases hq with ⟨s, hs, rfl⟩ | hq
    · refine ⟨s, hs, ?_⟩
      simp only [sectionNum]
      omega
    · rw [Set.mem_ofPred_eq] at hq
      obtain ⟨s, hs, hpl⟩ : ∃ s ∈ code, q ∈ extractLabels s.lines := by
        simpa using hq
      obtain ⟨len, hlen⟩ := memLabelOfExtractLabels s.lines q.1 q.2 hpl
      obtain ⟨hpid, _⟩ := hok s hs (.label q.1 q.2 len) hlen
      refine ⟨s, hs, ?_⟩
      simp only [sectionNum]
      omega
  · rintro ⟨s, hs, hsn⟩
    have hsn' : s.sectionId = n := by simpa using hsn
    refine ⟨(s.sectionId, 0), ?_, ?_⟩
    · rw [Set.mem_union]
      left
      exact ⟨s, by simpa using hs, rfl⟩
    · simpa using hsn'

/-- Original `stack_labels_ok_FST_code_labels_Section_num`
(`backendProofScript.sml:1330`): `labels_ok` implies the per-section
well-formedness, so the same image statement holds. HOL closes it by
`metis_tac [sec_labels_ok_FST_code_labels_Section_num, labels_ok_imp]`. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml"
  "stack_labels_ok_FST_code_labels_Section_num" 1330
  (words_as_type_indexed_bitvec)]
theorem labelsOk_fstGetCodeLabels_sectionNum {width : Nat} [NeZero width]
    (code : List (Section (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)))) :
    labelsOk code →
    (fun p : Nat × Nat => p.1) '' getCodeLabels code = {sectionNum sec | sec ∈ code} :=
  fun h => secLabelsOk_fstGetCodeLabels_sectionNum code (labelsOkImp code h).1

end Flapjack.Compiler.Backend.BackendProof
