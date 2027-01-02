module

public import Flapjack.Compiler.Backend.LabToTarget.PrefixZero
public import Flapjack.Compiler.Backend.LabToTarget.LabelAnnotations
public import Flapjack.Compiler.Backend.LabToTarget.LabelRuns
public import Flapjack.Compiler.Backend.LabToTarget.AddNopProps
public import Flapjack.Compiler.Backend.LabToTarget.PositionAppend

@[expose] public section
namespace Flapjack.Compiler.Backend.LabToTarget
open Flapjack Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString

/-- Flapjack infrastructure for a guarded first-line test. No total HOL HD
operation is introduced: false on [] is used only within the nonempty guard. -/
private def frontOne {width : Nat} [NeZero width] : List (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width)) (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)) → Prop
  | [] => False
  | line :: _ => isLabelHOL line = true ∧ lineLen line = 1

/-- Flapjack infrastructure spelling the consequent's nonempty/nonlabel guard. -/
private def frontNonlabel {width : Nat} [NeZero width] : List (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width)) (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)) → Prop
  | [] => False
  | line :: _ => isLabelHOL line ≠ true

/-- Flapjack infrastructure, with no independently named HOL original. -/
private theorem noFrontOne {width : Nat} [NeZero width] (lines : List (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width)) (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)))
    (h : labelPrefixZero lines) : ¬frontOne lines := by
  cases lines with
  | nil => simp [frontOne]
  | cons line lines =>
    rw [labelPrefixZero_cons_iff] at h
    rintro ⟨hl,hone⟩
    have := (h hl).1
    omega

/-- HOL `pad_section_labels` with guards on runs of labels in place of those on positions:
a `nop` in front of a label moves that label only. Both HD tests in HOL occur behind explicit
nonempty guards; their constructor-case rendering here avoids any dependence on the held
unguarded total HD/EL operations. -/
theorem padSection_labels {width : Nat} [NeZero width]
    (nop : List (BitVec 8)) (lines aux : List (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width)) (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)))
    (pos : Nat) (labs : List (Nat × Nat)) :
    labelRunsOk lines ∧ (∀ line ∈ lines, labelOne line) ∧
    ((match lines with
      | [] => False
      | line :: _ => isLabelHOL line = true ∧ lineLen line = 1) →
     (match aux with
      | [] => False
      | line :: _ => isLabelHOL line ≠ true)) →
    sectionLabels pos (padSection nop lines aux) labs =
      sectionLabels pos (aux.reverse ++ lines) labs := by
  change labelRunsOk lines ∧ (∀ line ∈ lines, labelOne line) ∧
    (frontOne lines → frontNonlabel aux) →
    sectionLabels pos (padSection nop lines aux) labs =
      sectionLabels pos (aux.reverse ++ lines) labs
  induction lines generalizing aux with
  | nil => simp [padSection]
  | cons line lines ih =>
    rintro ⟨⟨hrun,htail⟩,hone,hfront⟩
    have hones : ∀ line ∈ lines, labelOne line := fun l hm => hone l (by simp [hm])
    cases line with
    | asm a bytes len =>
      have hr := ih (.asm a (padBytes bytes len nop) len :: aux)
        ⟨htail,hones,by simp [frontNonlabel,isLabelHOL]⟩
      simpa [padSection,List.reverse_cons,List.append_assoc,sectionLabelsAppend,sectionLabels,lineLen] using hr
    | labAsm a word bytes len =>
      have hr := ih (.labAsm a word (padBytes bytes len nop) len :: aux)
        ⟨htail,hones,by simp [frontNonlabel,isLabelHOL]⟩
      simpa [padSection,List.reverse_cons,List.append_assoc,sectionLabelsAppend,sectionLabels,lineLen] using hr
    | label k1 k2 len =>
      have hn := noFrontOne lines (hrun rfl)
      by_cases hlen : len = 0
      · subst len
        have hr := ih (.label k1 k2 0 :: aux) ⟨htail,hones,fun h => False.elim (hn h)⟩
        simpa [padSection,List.reverse_cons,List.append_assoc] using hr
      · have hlen1 : len = 1 := by
          have hle : len ≤ 1 := hone (.label k1 k2 len) (by simp)
          omega
        have hb := hfront (by simp [frontOne,isLabelHOL,lineLen,hlen1])
        subst len
        cases aux with
        | nil => simp [frontNonlabel] at hb
        | cons previous rest =>
          cases previous with
          | label _ _ _ => simp [frontNonlabel,isLabelHOL] at hb
          | asm a bytes n =>
            have hr := ih (.label k1 k2 0::.asm a (bytes++nop) (n+1)::rest)
              ⟨htail,hones,fun h => False.elim (hn h)⟩
            simpa [padSection,addNop,List.reverse_cons,List.append_assoc,sectionLabelsAppend,sectionLabels,lineLen,Nat.add_assoc] using hr
          | labAsm a word bytes n =>
            have hr := ih (.label k1 k2 0::.labAsm a word (bytes++nop) (n+1)::rest)
              ⟨htail,hones,fun h => False.elim (hn h)⟩
            simpa [padSection,addNop,List.reverse_cons,List.append_assoc,sectionLabelsAppend,sectionLabels,lineLen,Nat.add_assoc] using hr

/-- HOL `pad_code_compute_labels` with the guard on runs of labels in place of that on
positions; arbitrary initial nested-map accumulator. -/
theorem padCode_computeLabels {width : Nat} [NeZero width]
    (nop : List (BitVec 8)) (pos : Nat) (code : List (Section (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width)) (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))))
    (acc : Spt (Spt Nat)) :
    (∀ sec ∈ code, secLabelOne sec) ∧
    (nop.length ≠ 1 → ∀ sec ∈ code, secLabelZero sec) ∧
    (∀ sec ∈ code, secLabelPrefixZero sec) ∧ (∀ sec ∈ code, labelRunsOk sec.lines) →
    computeLabelsAlt pos (padCode nop code) acc = computeLabelsAlt pos code acc := by
  induction code generalizing pos acc with
  | nil => simp [padCode,computeLabelsAlt]
  | cons sec code ih =>
    rintro ⟨hone,hzero,hprefix,hruns⟩
    have htone : ∀ sec ∈ code,secLabelOne sec := fun s hm => hone s (by simp [hm])
    have htzero : nop.length ≠ 1 → ∀ sec ∈ code,secLabelZero sec :=
      fun hn s hm => hzero hn s (by simp [hm])
    have htprefix : ∀ sec ∈ code,secLabelPrefixZero sec :=
      fun s hm => hprefix s (by simp [hm])
    have hp : labelPrefixZero sec.lines := hprefix sec (by simp)
    have hb : (match sec.lines with
      | [] => False
      | line :: _ => isLabelHOL line = true ∧ lineLen line = 1) → False := by
      cases heq : sec.lines with
      | nil => simp
      | cons line lines =>
        have hh : isLabelHOL line = true → lineLen line = 0 ∧ labelPrefixZero lines := by
          simpa [heq] using hp
        rintro ⟨hl,hlen⟩
        have := (hh hl).1
        omega
    have heq := padSection_labels nop sec.lines [] pos []
      ⟨hruns sec (by simp),hone sec (by simp),hb⟩
    simp only [List.reverse_nil,List.nil_append] at heq
    cases sec with
    | mk id lines =>
      simp only [padCode,computeLabelsAlt]
      rw [heq]
      exact ih (sectionLabels pos lines []).1
        (sptInsert id (sptFromAList ((0,pos) :: (sectionLabels pos lines []).2)) acc)
        ⟨htone,htzero,htprefix,fun s hm => hruns s (by simp [hm])⟩

end Flapjack.Compiler.Backend.LabToTarget
