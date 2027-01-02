module

public import Flapjack.Compiler.Backend.LabFuse.Proofs.Semantics
public import Flapjack.Compiler.Backend.LabThread.Proofs.CodeProperties

@[expose] public section

/-!
# The code after the pass meets the conditions of `lab_to_target`
-/

namespace Flapjack.Compiler.Backend.LabFuse

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps Flapjack.Compiler.Backend.LabProps.LabelSets
open Flapjack.Compiler.Backend.LabToTarget
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

variable {width : Nat} [NeZero width] {config : AsmConfigExact width} {claims : Claims}

/-- A replacement has no label, and the label that it can jump to is the one of the second line. It
is accepted by the configuration. -/
theorem fusePair_line {first second new : CodeLine width} {dead : Dead}
    (h : fusePair config claims first second dead = some new) :
    lineGetLabels new = lineGetLabels second ∧ lineOkPreHOL config new := by
  rcases fusePair_cases h with
    ⟨_, _, _, _, _, _, _, _, _, target, _, _, _, _, _, rfl, rfl, rfl, _⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, _, _, h⟩
  · cases target; exact ⟨rfl, trivial⟩
  · exact ⟨rfl, h⟩

/-- Every line is an old one, a `Skip` or a replacement. -/
theorem FusedLines.mem {lines lines' : List (CodeLine width)} (h : FusedLines config claims lines lines')
    {line : CodeLine width} (hmem : line ∈ lines') :
    line ∈ lines ∨ line = skipLine ∨
      ∃ first second dead, second ∈ lines ∧ fusePair config claims first second dead = some line := by
  induction h with
  | nil => exact .inl hmem
  | same head _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact .inl (.head _)
    · rcases ih hmem with h | h | ⟨f, s, d, h, hp⟩
      · exact .inl (.tail _ h)
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨f, s, d, .tail _ h, hp⟩)
  | @pair first second new lines lines' hp _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact .inr (.inr ⟨first, second, _, .tail _ (.head _), hp⟩)
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact .inr (.inl rfl)
    · rcases ih hmem with h | h | ⟨f, s, d, h, hp⟩
      · exact .inl (.tail _ (.tail _ h))
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨f, s, d, .tail _ (.tail _ h), hp⟩)

/-- Lines that are never part of a pair. -/
def Kept : CodeLine width → Bool
  | .label _ _ _ => true
  | .asm (.shareMem _ _ _) _ _ => true
  | .labAsm .install _ _ _ => true
  | .labAsm (.callFFI _) _ _ _ => true
  | _ => false

theorem FusedLines.kept {lines lines' : List (CodeLine width)}
    (h : FusedLines config claims lines lines') : lines'.filter Kept = lines.filter Kept := by
  induction h with
  | nil => rfl
  | same line _ ih => simp only [List.filter_cons, ih]
  | pair hp _ ih =>
    rcases fusePair_cases hp with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, _⟩ <;>
      simp [List.filter_cons, Kept, skipLine, ih]

theorem FusedLines.mem_iff {lines lines' : List (CodeLine width)}
    (h : FusedLines config claims lines lines') {line : CodeLine width} (hl : Kept line = true) :
    line ∈ lines' ↔ line ∈ lines := by
  have h1 : line ∈ lines'.filter Kept ↔ line ∈ lines' := by simp [hl]
  have h2 : line ∈ lines.filter Kept ↔ line ∈ lines := by simp [hl]
  rw [← h1, ← h2, h.kept]

theorem extractLabels_kept (lines : List (CodeLine width)) :
    extractLabels (lines.filter Kept) = extractLabels lines := by
  induction lines with
  | nil => rfl
  | cons line lines ih =>
    cases line with
    | label => rw [List.filter_cons_of_pos rfl]; simp only [extractLabels, ih]
    | asm instruction =>
      rw [List.filter_cons]
      split <;> simp [extractLabels, ih]
    | labAsm instruction =>
      rw [List.filter_cons]
      split <;> simp [extractLabels, ih]

theorem FusedLines.last {lines lines' : List (CodeLine width)}
    (h : FusedLines config claims lines lines') {line : CodeLine width} (hl : isLabelHOL line = true)
    (hlast : lines.getLast? = some line) : lines'.getLast? = some line := by
  induction h with
  | nil => exact hlast
  | @same head lines lines' h ih =>
    rw [List.getLast?_cons] at hlast ⊢
    cases hx : lines.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp hx
      cases h
      exact hlast
    | some x =>
      rw [hx] at hlast
      obtain rfl : x = line := Option.some.inj hlast
      rw [ih hx]
      rfl
  | @pair first second new lines lines' hp h ih =>
    rw [List.getLast?_cons, List.getLast?_cons] at hlast ⊢
    cases hx : lines.getLast? with
    | none =>
      rw [hx] at hlast
      obtain rfl : second = line := Option.some.inj hlast
      rw [(fusePair_noLabel hp).2.1] at hl
      exact absurd hl (by simp)
    | some x =>
      rw [hx] at hlast
      obtain rfl : x = line := Option.some.inj hlast
      rw [ih hx]
      rfl

theorem endsWithLabel_iff (sec : LabSectionHOL width) : secEndsWithLabelNative sec ↔
    ∃ line, sec.lines.getLast? = some line ∧ isLabelHOL line = true := by
  unfold secEndsWithLabelNative
  rw [List.getLast?_eq_head?_reverse]
  cases sec.lines.reverse <;> simp

theorem FusedCode.sections {code code' : LabProgHOL width} (h : FusedCode config claims code code') :
    code'.map Section.sectionId = code.map Section.sectionId := by
  induction h with
  | nil => rfl
  | cons k _ _ ih => simp only [List.map_cons, ih]

theorem FusedCode.mem {code code' : LabProgHOL width} (h : FusedCode config claims code code') :
    (∀ sec' ∈ code', ∃ sec ∈ code, sec.sectionId = sec'.sectionId ∧
      FusedLines config claims sec.lines sec'.lines) ∧
    (∀ sec ∈ code, ∃ sec' ∈ code', sec.sectionId = sec'.sectionId ∧
      FusedLines config claims sec.lines sec'.lines) := by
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

theorem FusedCode.kept {code code' : LabProgHOL width} (h : FusedCode config claims code code')
    {line : CodeLine width} (hl : Kept line = true) :
    (∃ sec ∈ code', line ∈ sec.lines) ↔ ∃ sec ∈ code, line ∈ sec.lines := by
  constructor
  · rintro ⟨sec', hsec, hmem⟩
    obtain ⟨sec, hs, -, hlines⟩ := h.mem.1 sec' hsec
    exact ⟨sec, hs, (hlines.mem_iff hl).mp hmem⟩
  · rintro ⟨sec, hsec, hmem⟩
    obtain ⟨sec', hs, -, hlines⟩ := h.mem.2 sec hsec
    exact ⟨sec', hs, (hlines.mem_iff hl).mpr hmem⟩

theorem FusedCode.fetched {code code' : LabProgHOL width} (h : FusedCode config claims code code')
    {line : CodeLine width} (hl : Kept line = true) :
    (∃ pc, asmFetchAux pc code' = some line) ↔ ∃ pc, asmFetchAux pc code = some line := by
  rw [LabThread.fetch_iff, LabThread.fetch_iff, h.kept hl]

theorem noInstall_fuse (config : AsmConfigExact width) (foreign : Dead) (code : LabProgHOL width)
    (h : noInstall code) : noInstall (fuse config foreign code) := by
  rcases fuse_cases config foreign code with hc | ⟨-, claims, -, -, hfused⟩
  · rwa [hc]
  · intro pc w bytes len hat
    obtain ⟨pc', hat'⟩ := (hfused.fetched rfl).mp ⟨pc, hat⟩
    exact h pc' _ _ _ hat'

theorem noShareMem_fuse (config : AsmConfigExact width) (foreign : Dead) (code : LabProgHOL width) :
    noShareMemInst (fuse config foreign code) ↔ noShareMemInst code := by
  rcases fuse_cases config foreign code with hc | ⟨-, claims, -, -, hfused⟩
  · rw [hc]
  · constructor
    · intro h pc op register address bytes len hat
      obtain ⟨pc', hat'⟩ := (hfused.fetched rfl).mpr ⟨pc, hat⟩
      exact h pc' _ _ _ _ _ hat'
    · intro h pc op register address bytes len hat
      obtain ⟨pc', hat'⟩ := (hfused.fetched rfl).mp ⟨pc, hat⟩
      exact h pc' _ _ _ _ _ hat'

theorem findFfiNames_kept (k : Nat) (lines : List (CodeLine width)) (rest : LabProgHOL width) :
    findFfiNames (⟨k, lines.filter Kept⟩ :: rest) = findFfiNames (⟨k, lines⟩ :: rest) := by
  induction lines with
  | nil => rfl
  | cons line lines ih =>
    cases line with
    | label => rw [List.filter_cons_of_pos rfl]; simp only [findFfiNames, ih]
    | asm instruction =>
      rw [List.filter_cons]
      split <;> simp [findFfiNames, ih]
    | labAsm instruction =>
      cases instruction with
      | install | callFFI => rw [List.filter_cons_of_pos rfl]; simp only [findFfiNames, ih]
      | _ => rw [List.filter_cons_of_neg (by simp [Kept])]; simp only [findFfiNames, ih]

theorem findFfiNames_fuse (config : AsmConfigExact width) (foreign : Dead)
    (code : LabProgHOL width) :
    findFfiNames (fuse config foreign code) = findFfiNames code := by
  rcases fuse_cases config foreign code with hc | ⟨-, claims, -, -, hfused⟩
  · rw [hc]
  · generalize fuse config foreign code = code' at hfused
    induction hfused with
    | nil => rfl
    | @cons k lines lines' rest rest' hlines _ ih =>
      have hrest : ∀ (lines : List (CodeLine width)), findFfiNames (⟨k, lines⟩ :: rest') =
          findFfiNames (⟨k, lines⟩ :: rest) := by
        intro lines
        induction lines with
        | nil => simpa [findFfiNames] using ih
        | cons line lines ihl =>
          cases line with
          | labAsm instruction => cases instruction <;> simp [findFfiNames, ihl]
          | _ => simp [findFfiNames, ihl]
      rw [← findFfiNames_kept, hlines.kept, findFfiNames_kept, hrest]

theorem goodCode_fuse {G : Type} (config : AsmConfigExact width) (foreign : Dead)
    (labels : Spt (Spt G))
    (code : LabProgHOL width) (h : goodCode config labels code) :
    goodCode config labels (fuse config foreign code) := by
  rcases fuse_cases config foreign code with hc | ⟨-, claims, -, -, hfused⟩
  · rwa [hc]
  generalize fuse config foreign code = code' at hfused
  obtain ⟨hend, hsec, hdistinct, hlabels, hdisjoint, htargets, hpre⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sec' hmem
    obtain ⟨sec, hs, -, hlines⟩ := hfused.mem.1 sec' hmem
    obtain ⟨line, hlast, hl⟩ := (endsWithLabel_iff sec).mp (hend sec hs)
    exact (endsWithLabel_iff sec').mpr ⟨line, hlines.last hl hlast, hl⟩
  · intro sec' hmem line hline
    obtain ⟨sec, hs, hid, hlines⟩ := hfused.mem.1 sec' hmem
    cases line with
    | label => rw [← hid]; exact hsec sec hs _ ((hlines.mem_iff rfl).mp hline)
    | _ => trivial
  · rw [hfused.sections]; exact hdistinct
  · intro sec' hmem
    obtain ⟨sec, hs, -, hlines⟩ := hfused.mem.1 sec' hmem
    rw [← extractLabels_kept, hlines.kept, extractLabels_kept]
    exact hlabels sec hs
  · simpa only [hfused.sections] using hdisjoint
  · have hcode : getCodeLabels code ⊆ getCodeLabels code' := by
      rintro label ⟨sec, hs, hlabel⟩
      obtain ⟨sec', hs', hid, hlines⟩ := hfused.mem.2 sec hs
      refine ⟨sec', hs', ?_⟩
      rcases hlabel with hlabel | ⟨n, ⟨line, hmem, hn⟩, rfl⟩
      · exact .inl (by rw [← hid]; exact hlabel)
      · refine .inr ⟨n, ⟨line, (hlines.mem_iff ?_).mpr hmem, hn⟩, by rw [hid]⟩
        cases line with
        | label => rfl
        | _ => simp [lineGetCodeLabels] at hn
    have hget : getLabels code' ⊆ getLabels code := by
      rintro label ⟨sec', hs', line, hmem, hlabel⟩
      obtain ⟨sec, hs, -, hlines⟩ := hfused.mem.1 sec' hs'
      rcases hlines.mem hmem with h | rfl | ⟨first, second, dead, h, hp⟩
      · exact ⟨sec, hs, line, h, hlabel⟩
      · simp [skipLine, lineGetLabels] at hlabel
      · exact ⟨sec, hs, second, h, (fusePair_line hp).1 ▸ hlabel⟩
    intro label hlabel
    rcases htargets ⟨hget hlabel.1, hlabel.2⟩ with h | h
    · exact .inl (hcode h)
    · exact .inr h
  · intro sec' hs' line hmem
    obtain ⟨sec, hs, -, hlines⟩ := hfused.mem.1 sec' hs'
    rcases hlines.mem hmem with h | rfl | ⟨first, second, dead, h, hp⟩
    · exact hpre sec hs line h
    · rfl
    · exact (fusePair_line hp).2

end Flapjack.Compiler.Backend.LabFuse
