module

public import Flapjack.Compiler.Backend.LabToTarget.ValidityNop
public import Flapjack.Compiler.Backend.LabToTarget.SectionLength

@[expose] public section
namespace Flapjack.Compiler.Backend.LabToTarget
open Flapjack Flapjack.Misc Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString

/-- Flapjack infrastructure: full validity equates recorded and physical length.
No independently named original theorem is claimed for this projection. -/
private theorem lineOk_annotationLength {width : Nat} [NeZero width]
    (c : AsmConfigExact width) (labs : Spt (Spt Nat)) (ffis : List HolFfiName)
    (pos : Nat) (line : LabLineHOL width) (h : lineOk c labs ffis pos line) :
    lineLen line = lineLength line := by
  have hl := lineEncWithNop_lengthOk c.encode labs ffis pos line
    (lineOk_lineEncWithNop c labs ffis pos line h)
  cases line with
  | label sid lid len =>
    have hz : len = 0 := by simpa [lineLengthOk,lineBytes,lineLen] using hl.symm
    simp [lineLen,lineLength,hz]
  | asm _ _ _ => simpa [lineLengthOk,lineBytes,lineLen,lineLength] using hl.symm
  | labAsm _ _ _ _ => simpa [lineLengthOk,lineBytes,lineLen,lineLength] using hl.symm

/-- Full original split at the actual annotated section length. -/
@[hol "cakeml/compiler/backend/proofs/lab_to_targetProofScript.sml"
  "all_enc_ok_split" (words_as_type_indexed_bitvec)]
theorem allEncOk_split {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (labs : Spt (Spt Nat)) (ffis : List HolFfiName) (pos k : Nat)
    (lines : List (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))) (rest : List (Section (LabLineHOL width))) :
    allEncOk c labs ffis pos (⟨k,lines⟩::rest) →
      allEncOk c labs ffis pos [⟨k,lines⟩] ∧
      allEncOk c labs ffis (pos + secLength lines 0) rest := by
  rw [allEncOk_cons]
  rintro ⟨ht,he,hl⟩
  have hlength := secLength_sumLineLength lines 0
    (linesEncWithNop_lengthOk c.encode labs ffis pos lines
      (linesOk_linesEncWithNop c labs ffis pos lines hl))
  constructor
  · rw [allEncOk_cons]
    exact ⟨by simp [allEncOk],he,hl⟩
  · simpa [hlength] using ht

/-- Full original section-end evenness under actual encoding validity. -/
@[hol "cakeml/compiler/backend/proofs/lab_to_targetProofScript.sml"
  "all_enc_ok_even" (words_as_type_indexed_bitvec)]
theorem allEncOk_even {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (labs : Spt (Spt Nat)) (ffis : List HolFfiName) (k : Nat)
    (lines : List (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))) (pos : Nat) :
    allEncOk c labs ffis pos [⟨k,lines⟩] → (secLength lines pos) % 2 = 0 := by
  rw [allEncOk_cons]
  rintro ⟨_,he,hl⟩
  have hlength := secLength_sumLineLength lines pos
    (linesEncWithNop_lengthOk c.encode labs ffis pos lines
      (linesOk_linesEncWithNop c labs ffis pos lines hl))
  simpa [hlength,Nat.add_comm] using he
/-- The start of every section has an even position: validity, the actual returned lookup,
old lookup parity, and initial evenness are the four guards. HOL
(`all_enc_ok_lab_lookup_even`) has it for every label. -/
theorem allEncOk_computeLabels_lookup_even {width : Nat} [NeZero width]
    (c : AsmConfigExact width) (labs : Spt (Spt Nat)) (ffis : List HolFfiName)
    (pos : Nat) (code : List (Section (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))))
    (outer : Nat) (acc : Spt (Spt Nat)) (value : Nat) :
    allEncOk c labs ffis pos code ∧
    labLookup outer 0 (computeLabelsAlt pos code acc) = some value ∧
    (∀ x,labLookup outer 0 acc = some x → x % 2 = 0) ∧ pos % 2 = 0 → value % 2 = 0 := by
  induction code generalizing pos acc with
  | nil => rintro ⟨_,hl,ha,_⟩; exact ha value hl
  | cons sec rest ih =>
    rcases sec with ⟨k,lines⟩
    rintro ⟨hv,hl,ha,he⟩
    have hs := allEncOk_split c labs ffis pos k lines rest hv
    have hend := allEncOk_even c labs ffis k lines pos hs.1
    generalize hsec : sectionLabels pos lines [] = entry
    rcases entry with ⟨newPos,secLabs⟩
    have hp : newPos = secLength lines pos := by
      have hn := sectionLabelsSecLength pos lines []
      simpa [hsec] using hn
    have ht : allEncOk c labs ffis newPos rest := by
      have hadd : secLength lines pos = secLength lines 0 + pos := by
        simpa using secLengthAdd lines 0 pos
      have hpos : newPos = pos + secLength lines 0 := by omega
      simpa [hpos] using hs.2
    let tree := sptFromAList ((0,pos)::secLabs)
    have hacc : ∀ x,labLookup outer 0 (sptInsert k tree acc) = some x → x % 2 = 0 := by
      intro x hx
      by_cases hk : outer = k
      · subst outer
        simp only [labLookup,sptLookup_sptInsert_same] at hx
        change sptLookup 0 (sptFromAList ((0,pos)::secLabs)) = some x at hx
        rw [sptLookup_sptFromAList] at hx
        simp [sptAListLookup] at hx
        subst x
        exact he
      · apply ha x
        simpa only [labLookup,sptLookup_sptInsert_ne k outer tree acc hk] using hx
    simp only [computeLabelsAlt,hsec] at hl
    exact ih newPos (sptInsert k tree acc) ⟨ht,hl,hacc,by simpa [hp] using hend⟩
end Flapjack.Compiler.Backend.LabToTarget
