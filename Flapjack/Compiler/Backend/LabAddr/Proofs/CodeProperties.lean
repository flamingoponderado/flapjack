module

public import Flapjack.Compiler.Backend.LabAddr.Proofs.Semantics
public import Flapjack.Compiler.Backend.LabFuse.Proofs.CodeProperties

@[expose] public section

/-!
# The code after the pass meets the conditions of `lab_to_target`
-/

namespace Flapjack.Compiler.Backend.LabAddr

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabFuse
open Flapjack.Compiler.Backend.LabProps Flapjack.Compiler.Backend.LabProps.LabelSets
open Flapjack.Compiler.Backend.LabToTarget
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

variable {width : Nat} [NeZero width] {config : AsmConfigExact width} {claims : Claims}
  {pending : Pending width} {lines lines' : List (CodeLine width)} {code code' : LabProgHOL width}

/-- Every line is an old one or an instruction that the configuration accepts. -/
theorem LinesTo.mem (h : LinesTo config claims pending lines lines') {line : CodeLine width}
    (hmem : line ∈ lines') : line ∈ lines ∨ ∃ instruction bytes len,
      line = .asm (.asmi instruction) bytes len ∧ asmOkExact instruction config = true := by
  induction h with
  | nil => exact .inl hmem
  | step hstep _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rcases stepLine_line hstep with rfl | ⟨-, h⟩
      · exact .inl (.head _)
      · exact .inr h
    · exact (ih hmem).imp (.tail _) id

theorem LinesTo.kept (h : LinesTo config claims pending lines lines') :
    lines'.filter Kept = lines.filter Kept := by
  induction h with
  | nil => rfl
  | step hstep _ ih =>
    rcases stepLine_line hstep with rfl | ⟨⟨_, _, _, rfl⟩, _, _, _, rfl, _⟩
    · simp only [List.filter_cons, ih]
    · simp [List.filter_cons, Kept, ih]

theorem LinesTo.mem_iff (h : LinesTo config claims pending lines lines') {line : CodeLine width}
    (hl : Kept line = true) : line ∈ lines' ↔ line ∈ lines := by
  have h1 : line ∈ lines'.filter Kept ↔ line ∈ lines' := by simp [hl]
  have h2 : line ∈ lines.filter Kept ↔ line ∈ lines := by simp [hl]
  rw [← h1, ← h2, h.kept]

theorem LinesTo.last (h : LinesTo config claims pending lines lines') {line : CodeLine width}
    (hl : isLabelHOL line = true) (hlast : lines.getLast? = some line) :
    lines'.getLast? = some line := by
  induction h with
  | nil => exact hlast
  | @step postpone pending rest head head' lines lines' hstep h ih =>
    rw [List.getLast?_cons] at hlast ⊢
    cases hx : lines.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp hx
      cases h
      rw [hx] at hlast
      obtain rfl : head = line := Option.some.inj hlast
      rw [(stepLine_label hl hstep).2.2]
      rfl
    | some x =>
      rw [hx] at hlast
      obtain rfl : x = line := Option.some.inj hlast
      rw [ih hx]
      rfl

theorem CodeTo.sections (h : CodeTo config claims code code') :
    code'.map Section.sectionId = code.map Section.sectionId := by
  induction h with
  | nil => rfl
  | cons k _ _ ih => simp only [List.map_cons, ih]

theorem CodeTo.mem (h : CodeTo config claims code code') :
    (∀ sec' ∈ code', ∃ sec ∈ code, sec.sectionId = sec'.sectionId ∧
      LinesTo config claims [] sec.lines sec'.lines) ∧
    (∀ sec ∈ code, ∃ sec' ∈ code', sec.sectionId = sec'.sectionId ∧
      LinesTo config claims [] sec.lines sec'.lines) := by
  induction h with
  | nil => exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | @cons k lines lines' rest rest' hlines _ ih =>
    constructor
    · intro sec' hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨_, .head _, rfl, hlines⟩
      · obtain ⟨sec, h, hh⟩ := ih.1 sec' hmem
        exact ⟨sec, .tail _ h, hh⟩
    · intro sec hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨_, .head _, rfl, hlines⟩
      · obtain ⟨sec', h, hh⟩ := ih.2 sec hmem
        exact ⟨sec', .tail _ h, hh⟩

theorem CodeTo.kept (h : CodeTo config claims code code') {line : CodeLine width}
    (hl : Kept line = true) :
    (∃ sec ∈ code', line ∈ sec.lines) ↔ ∃ sec ∈ code, line ∈ sec.lines := by
  constructor
  · rintro ⟨sec', hsec, hmem⟩
    obtain ⟨sec, hs, -, hlines⟩ := h.mem.1 sec' hsec
    exact ⟨sec, hs, (hlines.mem_iff hl).mp hmem⟩
  · rintro ⟨sec, hsec, hmem⟩
    obtain ⟨sec', hs, -, hlines⟩ := h.mem.2 sec hsec
    exact ⟨sec', hs, (hlines.mem_iff hl).mpr hmem⟩

theorem CodeTo.fetched (h : CodeTo config claims code code') {line : CodeLine width}
    (hl : Kept line = true) :
    (∃ pc, asmFetchAux pc code' = some line) ↔ ∃ pc, asmFetchAux pc code = some line := by
  rw [LabThread.fetch_iff, LabThread.fetch_iff, h.kept hl]

theorem noInstall_fold (config : AsmConfigExact width) (foreign : Dead) (code : LabProgHOL width)
    (h : noInstall code) : noInstall (fold config foreign code) := by
  rcases fold_cases config foreign code with hc | ⟨claims, -, -, hto⟩
  · rwa [hc]
  · intro pc w bytes len hat
    obtain ⟨pc', hat'⟩ := (hto.fetched rfl).mp ⟨pc, hat⟩
    exact h pc' _ _ _ hat'

theorem noShareMem_fold (config : AsmConfigExact width) (foreign : Dead) (code : LabProgHOL width) :
    noShareMemInst (fold config foreign code) ↔ noShareMemInst code := by
  rcases fold_cases config foreign code with hc | ⟨claims, -, -, hto⟩
  · rw [hc]
  · constructor
    · intro h pc op register address bytes len hat
      obtain ⟨pc', hat'⟩ := (hto.fetched rfl).mpr ⟨pc, hat⟩
      exact h pc' _ _ _ _ _ hat'
    · intro h pc op register address bytes len hat
      obtain ⟨pc', hat'⟩ := (hto.fetched rfl).mp ⟨pc, hat⟩
      exact h pc' _ _ _ _ _ hat'

theorem goodCode_fold {G : Type} (config : AsmConfigExact width) (foreign : Dead)
    (labels : Spt (Spt G))
    (code : LabProgHOL width) (h : goodCode config labels code) :
    goodCode config labels (fold config foreign code) := by
  rcases fold_cases config foreign code with hc | ⟨claims, -, -, hto⟩
  · rwa [hc]
  generalize fold config foreign code = code' at hto
  obtain ⟨hend, hsec, hdistinct, hlabels, hdisjoint, htargets, hpre⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sec' hmem
    obtain ⟨sec, hs, -, hlines⟩ := hto.mem.1 sec' hmem
    obtain ⟨line, hlast, hl⟩ := (endsWithLabel_iff sec).mp (hend sec hs)
    exact (endsWithLabel_iff sec').mpr ⟨line, hlines.last hl hlast, hl⟩
  · intro sec' hmem line hline
    obtain ⟨sec, hs, hid, hlines⟩ := hto.mem.1 sec' hmem
    cases line with
    | label => rw [← hid]; exact hsec sec hs _ ((hlines.mem_iff rfl).mp hline)
    | _ => trivial
  · rw [hto.sections]; exact hdistinct
  · intro sec' hmem
    obtain ⟨sec, hs, -, hlines⟩ := hto.mem.1 sec' hmem
    rw [← extractLabels_kept, hlines.kept, extractLabels_kept]
    exact hlabels sec hs
  · simpa only [hto.sections] using hdisjoint
  · have hcode : getCodeLabels code ⊆ getCodeLabels code' := by
      rintro label ⟨sec, hs, hlabel⟩
      obtain ⟨sec', hs', hid, hlines⟩ := hto.mem.2 sec hs
      refine ⟨sec', hs', ?_⟩
      rcases hlabel with hlabel | ⟨n, ⟨line, hmem, hn⟩, rfl⟩
      · exact .inl (by rw [← hid]; exact hlabel)
      · refine .inr ⟨n, ⟨line, (hlines.mem_iff ?_).mpr hmem, hn⟩, by rw [hid]⟩
        cases line with
        | label => rfl
        | _ => simp [lineGetCodeLabels] at hn
    have hget : getLabels code' ⊆ getLabels code := by
      rintro label ⟨sec', hs', line, hmem, hlabel⟩
      obtain ⟨sec, hs, -, hlines⟩ := hto.mem.1 sec' hs'
      rcases hlines.mem hmem with h | ⟨_, _, _, rfl, _⟩
      · exact ⟨sec, hs, line, h, hlabel⟩
      · simp [lineGetLabels] at hlabel
    intro label hlabel
    rcases htargets ⟨hget hlabel.1, hlabel.2⟩ with h | h
    · exact .inl (hcode h)
    · exact .inr h
  · intro sec' hs' line hmem
    obtain ⟨sec, hs, -, hlines⟩ := hto.mem.1 sec' hs'
    rcases hlines.mem hmem with h | ⟨_, _, _, rfl, h⟩
    · exact hpre sec hs line h
    · exact h

end Flapjack.Compiler.Backend.LabAddr
