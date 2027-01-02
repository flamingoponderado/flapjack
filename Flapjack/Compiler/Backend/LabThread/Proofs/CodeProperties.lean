module

public import Flapjack.Compiler.Backend.LabThread.Proofs.Semantics
public import Flapjack.Compiler.Backend.LabToTarget.GoodCode
public import Flapjack.Compiler.Backend.LabToTarget.CodeSafety
public import Flapjack.Compiler.Backend.LabToTarget.ShmemInfo

@[expose] public section

/-!
# The threaded code meets the conditions of `lab_to_target`
-/

namespace Flapjack.Compiler.Backend.LabThread

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps Flapjack.Compiler.Backend.LabProps.LabelSets
open Flapjack.Compiler.Backend.LabToTarget
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

variable {width : Nat} [NeZero width]

theorem thread_cases (code : LabProgHOL width) :
    thread code = code ∨ thread code = threadJumps code := by
  unfold thread; split <;> simp

theorem mem_mapLines {change : CodeLine width → CodeLine width} {code : LabProgHOL width}
    {sec : LabSectionHOL width} (h : sec ∈ mapLines change code) :
    ∃ old ∈ code, sec = ⟨old.sectionId, old.lines.map change⟩ := by
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp h
  exact ⟨old, hold, rfl⟩

theorem mapLines_sectionIds (change : CodeLine width → CodeLine width) (code : LabProgHOL width) :
    (mapLines change code).map Section.sectionId = code.map Section.sectionId := by
  simp [mapLines]

theorem extractLabels_map (jumps : JumpMap) (lines : List (LabLineHOL width)) :
    extractLabels (lines.map (threadLine jumps)) = extractLabels lines := by
  induction lines with
  | nil => rfl
  | cons line lines ih =>
    cases line with
    | labAsm instruction => cases instruction <;> simpa [threadLine, extractLabels] using ih
    | _ => simp [threadLine, extractLabels, ih]

theorem getCodeLabels_thread (jumps : JumpMap) (code : LabProgHOL width) :
    getCodeLabels (mapLines (threadLine jumps) code) = getCodeLabels code := by
  have hl : ∀ line : LabLineHOL width,
      lineGetCodeLabels (threadLine jumps line) = lineGetCodeLabels line := by
    intro line
    cases line with
    | labAsm instruction => cases instruction <;> rfl
    | _ => rfl
  ext label
  simp [getCodeLabels, secGetCodeLabels, mapLines, hl]

def labelOf : Lab → Nat × Nat
  | .lab a b => (a, b)

theorem reaches_label {code : LabProgHOL width} {first last : Lab} (h : Reaches code first last) :
    last = first ∨ labelOf last ∈ getLabels code := by
  induction h with
  | refl => exact .inl rfl
  | @step a b pc next last hpc hat _ ih =>
    right
    rcases ih with rfl | ih
    · obtain ⟨w, bytes, len, hat⟩ := hat
      obtain ⟨_, sec, hsec, hline⟩ := (fetch_iff code _).mp ⟨pc, hat⟩
      refine ⟨sec, hsec, _, hline, ?_⟩
      cases last
      exact rfl
    · exact ih

theorem getLabels_threadJumps (code : LabProgHOL width) :
    getLabels (threadJumps code) ⊆ getLabels code := by
  rintro label ⟨sec, hsec, line, hline, hlabel⟩
  obtain ⟨old, hold, rfl⟩ := mem_mapLines hsec
  obtain ⟨line, hmem, rfl⟩ := List.mem_map.mp hline
  have same : label ∈ lineGetLabels line → label ∈ getLabels code :=
    fun h => ⟨old, hold, line, hmem, h⟩
  cases line with
  | labAsm instruction w bytes len =>
    cases instruction with
    | jump target =>
      rcases reaches_label (finalTarget_reaches code target) with h | h
      · exact same (by simpa only [threadLine, h] using hlabel)
      · simp only [threadLine] at hlabel
        generalize finalTarget (jumpMap code) target = last at h hlabel
        cases last
        cases hlabel
        exact h
    | jumpCmp comparison register operand target =>
      rcases reaches_label (finalTarget_reaches code target) with h | h
      · exact same (by simpa only [threadLine, h] using hlabel)
      · simp only [threadLine] at hlabel
        generalize finalTarget (jumpMap code) target = last at h hlabel
        cases last
        cases hlabel
        exact h
    | _ => exact same hlabel
  | _ => exact same hlabel

theorem goodCode_thread {G : Type} (config : AsmConfigExact width) (labels : Spt (Spt G))
    (code : LabProgHOL width) (h : goodCode config labels code) :
    goodCode config labels (thread code) := by
  rcases thread_cases code with hc | hc <;> rw [hc]
  · exact h
  obtain ⟨hend, hsec, hdistinct, hlabels, hdisjoint, htargets, hpre⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sec hmem
    obtain ⟨old, hold, rfl⟩ := mem_mapLines hmem
    have h := hend old hold
    unfold secEndsWithLabelNative at h ⊢
    rw [← List.map_reverse]
    cases hr : old.lines.reverse with
    | nil => simp [hr] at h
    | cons line lines =>
      simp only [hr] at h
      simpa only [List.map_cons, (threadLine_keepsLabels (jumpMap code) line).2] using h
  · intro sec hmem line hline
    obtain ⟨old, hold, rfl⟩ := mem_mapLines hmem
    obtain ⟨line, hmem, rfl⟩ := List.mem_map.mp hline
    have h := hsec old hold line hmem
    cases line with
    | labAsm instruction => cases instruction <;> exact trivial
    | _ => exact h
  · exact (mapLines_sectionIds _ code).symm ▸ hdistinct
  · intro sec hmem
    obtain ⟨old, hold, rfl⟩ := mem_mapLines hmem
    rw [extractLabels_map]
    exact hlabels old hold
  · have h := mapLines_sectionIds (threadLine (jumpMap code)) code
    unfold threadJumps
    simpa only [h] using hdisjoint
  · intro label hlabel
    have hc := getCodeLabels_thread (jumpMap code) code
    unfold threadJumps
    simp only [hc]
    exact htargets ⟨getLabels_threadJumps code hlabel.1, hlabel.2⟩
  · intro sec hmem line hline
    obtain ⟨old, hold, rfl⟩ := mem_mapLines hmem
    obtain ⟨line, hmem, rfl⟩ := List.mem_map.mp hline
    have h := hpre old hold line hmem
    cases line with
    | labAsm instruction => cases instruction <;> exact trivial
    | _ => exact h

theorem findFfiNames_thread (code : LabProgHOL width) :
    findFfiNames (thread code) = findFfiNames code := by
  rcases thread_cases code with hc | hc <;> rw [hc]
  unfold threadJumps
  simp only
  clear hc
  generalize jumpMap code = jumps
  induction code with
  | nil => rfl
  | cons sec rest ih =>
    rcases sec with ⟨k, lines⟩
    induction lines with
    | nil => simpa [mapLines, findFfiNames] using ih
    | cons line lines ihl =>
      simp only [mapLines, List.map_cons] at ihl ⊢
      cases line with
      | labAsm instruction => cases instruction <;> simp [threadLine, findFfiNames, ihl]
      | _ => simp [threadLine, findFfiNames, ihl]

theorem noShareMem_thread (code : LabProgHOL width) :
    noShareMemInst (thread code) ↔ noShareMemInst code := by
  rcases thread_cases code with hc | hc <;> rw [hc]
  have hf := fun pc => asmFetchAux_mapLines (threadLine_keepsLabels (jumpMap code)) pc code
  refine forall_congr' fun pc => ?_
  refine forall_congr' fun op => forall_congr' fun register => forall_congr' fun address =>
    forall_congr' fun bytes => forall_congr' fun len => not_congr ?_
  unfold threadJumps
  simp only [hf]
  cases asmFetchAux pc code with
  | none => simp
  | some line =>
    cases line with
    | labAsm instruction => cases instruction <;> simp [threadLine]
    | _ => simp [threadLine]

theorem noInstall_thread (code : LabProgHOL width) (h : noInstall code) :
    noInstall (thread code) := by
  rcases thread_cases code with hc | hc <;> rw [hc]
  · exact h
  intro pc w bytes len hat
  unfold threadJumps at hat
  simp only [asmFetchAux_mapLines (threadLine_keepsLabels (jumpMap code)) pc code] at hat
  cases hl : asmFetchAux pc code with
  | none => simp [hl] at hat
  | some line =>
    rw [hl] at hat
    cases line with
    | labAsm instruction w' bytes' len' =>
      cases instruction with
      | install => exact h pc _ _ _ hl
      | _ => simp [threadLine] at hat
    | _ => simp [threadLine] at hat

end Flapjack.Compiler.Backend.LabThread
