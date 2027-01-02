module

public import Flapjack.Compiler.Backend.LabToTarget.CodeSimilar.LabelUpdates
public import Flapjack.Compiler.Backend.LabToTarget.UpdatePosition
public import Flapjack.Compiler.Backend.LabToTarget.PrefixPreservation
public import Flapjack.Compiler.Backend.LabToTarget.PrefixPaddingLength
public import Flapjack.Compiler.Backend.LabToTarget.SimpleEncoder
public import Flapjack.Compiler.Backend.LabProps.SectionEnd

@[expose] public section

/-!
# Where `linesUpdLabLen` asks for a `nop`

CakeML makes the position of every label even, so its proofs carry "an even label has
length 0, an odd one 1" (`labLenPosOk`) through the passes. Here only the end of a section
is even. What the padding proofs need is weaker and has no positions in it: a label
directly after a label has length 0 (`labelRunsOk`), so that the `nop` a label asks for
always goes into the instruction before it and moves no other label. Flapjack
infrastructure, no HOL counterpart.
-/
namespace Flapjack.Compiler.Backend.LabToTarget
open Flapjack Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString
open Flapjack.Compiler.Backend.LabProps

/-- A label that follows a label has length 0. -/
def labelRunsOk {width : Nat} [NeZero width] : List (LabLineHOL width) → Prop
  | [] => True
  | line :: rest => (isLabelHOL line = true → labelPrefixZero rest) ∧ labelRunsOk rest

/-- The labels at the start stay without a `nop`, if the position is even or an instruction
follows them. -/
theorem linesUpdLabLen_prefixZero {width : Nat} [NeZero width]
    (ls : List (LabLineHOL width)) (pos : Nat) (h : pos % 2 = 0 ∨ onlyLabels ls = false) :
    labelPrefixZero (linesUpdLabLen pos ls []).1 := by
  induction ls generalizing pos with
  | nil => simp [linesUpdLabLen]
  | cons line tail ih =>
    cases line with
    | label k1 k2 len =>
      have hc : pos % 2 = 0 ∨ onlyLabels tail = false := by simpa [onlyLabels] using h
      simp only [linesUpdLabLen, ite_eq_left hc, Nat.add_zero]
      rw [linesUpdLabLen_aux]
      simpa [isLabelHOL, lineLen] using ih pos hc
    | asm a bytes len =>
      simp only [linesUpdLabLen]
      rw [linesUpdLabLen_aux]
      simp [isLabelHOL]
    | labAsm a w bytes len =>
      simp only [linesUpdLabLen]
      rw [linesUpdLabLen_aux]
      simp [isLabelHOL]

theorem linesUpdLabLen_runsOk {width : Nat} [NeZero width]
    (ls : List (LabLineHOL width)) (pos : Nat) :
    labelRunsOk (linesUpdLabLen pos ls []).1 := by
  induction ls generalizing pos with
  | nil => simp [linesUpdLabLen, labelRunsOk]
  | cons line tail ih =>
    cases line with
    | label k1 k2 len =>
      simp only [linesUpdLabLen]
      rw [linesUpdLabLen_aux]
      refine ⟨fun _ => ?_, ih _⟩
      apply linesUpdLabLen_prefixZero
      by_cases hc : pos % 2 = 0 ∨ onlyLabels tail = false
      · simpa only [ite_eq_left hc, Nat.add_zero] using hc
      · rw [ite_eq_right hc]
        left
        omega
    | asm a bytes len =>
      simp only [linesUpdLabLen]
      rw [linesUpdLabLen_aux]
      exact ⟨fun h => by simp [isLabelHOL] at h, ih _⟩
    | labAsm a w bytes len =>
      simp only [linesUpdLabLen]
      rw [linesUpdLabLen_aux]
      exact ⟨fun h => by simp [isLabelHOL] at h, ih _⟩

theorem updLabLen_runsOk {width : Nat} [NeZero width]
    (code : List (Section (LabLineHOL width))) (pos : Nat) :
    ∀ sec ∈ updLabLen pos code, labelRunsOk sec.lines := by
  induction code generalizing pos with
  | nil => simp [updLabLen]
  | cons sec rest ih =>
    rcases sec with ⟨id, lines⟩
    have hr := ih (linesUpdLabLen pos lines []).2
    simpa [updLabLen] using And.intro (linesUpdLabLen_runsOk lines pos) hr

theorem encLinesAgainSimp_runsOk {width : Nat} [NeZero width]
    (labs : Spt (Spt Nat)) (ffis : List HolFfiName) (enc : HolAsm width → List (BitVec 8))
    (ls : List (LabLineHOL width)) (pos : Nat) :
    labelRunsOk ls → labelRunsOk (encLinesAgainSimp labs ffis pos enc ls).1 := by
  induction ls generalizing pos with
  | nil => exact fun _ => by simp [encLinesAgainSimp, labelRunsOk]
  | cons line tail ih =>
    rintro ⟨h0, ht⟩
    cases line <;> simp only [encLinesAgainSimp]
    all_goals try split
    all_goals
      refine ⟨fun h => ?_, ih _ ht⟩
      first
      | (simp [isLabelHOL] at h; done)
      | exact encLinesAgainSimp_labelPrefixZero labs ffis _ enc tail _ _ ⟨rfl, h0 rfl⟩

theorem encSecsAgain_runsOk {width : Nat} [NeZero width]
    (labs : Spt (Spt Nat)) (ffis : List HolFfiName) (enc : HolAsm width → List (BitVec 8))
    (code res : List (Section (LabLineHOL width))) (pos : Nat) (ok : Bool) :
    encSecsAgain pos labs ffis enc code = (res, ok) ∧ (∀ sec ∈ code, labelRunsOk sec.lines) →
      ∀ sec ∈ res, labelRunsOk sec.lines := by
  induction code generalizing pos res ok with
  | nil =>
    rintro ⟨heq, _⟩
    simp only [encSecsAgain, Prod.mk.injEq] at heq
    rcases heq with ⟨heq, _⟩; subst res; simp
  | cons sec tail ih =>
    rcases sec with ⟨id, ls⟩
    rintro ⟨heq, hls⟩
    simp only [encSecsAgain] at heq
    rw [encLinesAgainSimp_eq] at heq
    have hfirst := encLinesAgainSimp_runsOk labs ffis enc ls pos (hls ⟨id, ls⟩ (by simp))
    generalize hl : encLinesAgainSimp labs ffis pos enc ls = lr at heq hfirst
    rcases lr with ⟨ls', flag⟩
    simp only [List.reverse_nil, List.nil_append, Bool.true_and] at heq
    generalize hr : encSecsAgain (secLength ls' pos) labs ffis enc tail = rr at heq
    rcases rr with ⟨rest, flag'⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hres, hflag⟩
    subst res
    have htail := ih rest _ flag' ⟨hr, fun sec hm => hls sec (by simp [hm])⟩
    simpa using And.intro hfirst htail

/-! ## Every section has an even length -/

private theorem ends_iff {width : Nat} [NeZero width] (sec : Section (LabLineHOL width)) :
    secEndsWithLabelNative sec ↔ sec.lines ≠ [] ∧ lastLabel sec.lines = true := by
  unfold secEndsWithLabelNative lastLabel
  rw [List.getLast?_eq_head?_reverse]
  have hn : sec.lines ≠ [] ↔ sec.lines.reverse ≠ [] := by simp
  rw [hn]
  cases sec.lines.reverse <;> simp

theorem updLabLen_evenSections {width : Nat} [NeZero width]
    (code : List (Section (LabLineHOL width))) (pos : Nat) :
    pos % 2 = 0 ∧ (∀ sec ∈ code, secEndsWithLabelNative sec) →
      ∀ sec ∈ updLabLen pos code, (sec.lines.map lineLen).sum % 2 = 0 := by
  induction code generalizing pos with
  | nil => simp [updLabLen]
  | cons sec rest ih =>
    rcases sec with ⟨id, ls⟩
    rintro ⟨hp, hends⟩
    have hend := (ends_iff ⟨id, ls⟩).mp (hends ⟨id, ls⟩ (by simp))
    have hout := linesUpdLabLen_evenLength pos ls [] (by simp [hend.1, hend.2, hp])
    have hpos := linesUpdLabLen_position pos ls []
    simp only [List.map_nil, List.sum_nil, Nat.sub_zero] at hpos
    have hr := ih (linesUpdLabLen pos ls []).2 ⟨by omega, fun s hm => hends s (by simp [hm])⟩
    simpa [updLabLen] using And.intro hout hr

theorem encSecsAgain_evenSections {width : Nat} [NeZero width]
    (labs : Spt (Spt Nat)) (ffis : List HolFfiName) (enc : HolAsm width → List (BitVec 8))
    (code res : List (Section (LabLineHOL width))) (pos : Nat) :
    encSecsAgain pos labs ffis enc code = (res, true) ∧
      (∀ sec ∈ code, (sec.lines.map lineLen).sum % 2 = 0) →
      ∀ sec ∈ res, (sec.lines.map lineLen).sum % 2 = 0 := by
  induction code generalizing pos res with
  | nil =>
    rintro ⟨heq, _⟩
    simp only [encSecsAgain, Prod.mk.injEq] at heq
    rcases heq with ⟨heq, _⟩; subst res; simp
  | cons sec tail ih =>
    rcases sec with ⟨id, ls⟩
    rintro ⟨heq, hls⟩
    simp only [encSecsAgain] at heq
    rw [encLinesAgainSimp_eq] at heq
    generalize hl : encLinesAgainSimp labs ffis pos enc ls = lr at heq
    rcases lr with ⟨ls', flag⟩
    simp only [List.reverse_nil, List.nil_append, Bool.true_and] at heq
    generalize hr : encSecsAgain (secLength ls' pos) labs ffis enc tail = rr at heq
    rcases rr with ⟨rest, flag'⟩
    simp only [Prod.mk.injEq, Bool.and_eq_true] at heq
    rcases heq with ⟨hres, hflag, hflag'⟩
    subst res flag flag'
    have hlen := encLinesAgainSimp_len labs ffis pos enc ls ls' hl
    have hfirst := hls ⟨id, ls⟩ (by simp)
    have htail := ih rest _ ⟨hr, fun sec hm => hls sec (by simp [hm])⟩
    simpa [hlen] using And.intro hfirst htail

theorem padCode_evenSections {width : Nat} [NeZero width] (nop : List (BitVec 8))
    (code : List (Section (LabLineHOL width))) :
    (nop.length ≠ 1 → ∀ sec ∈ code, secLabelZero sec) ∧
    (∀ sec ∈ code, secLabelOne sec) ∧ (∀ sec ∈ code, secLabelPrefixZero sec) ∧
    (∀ sec ∈ code, (sec.lines.map lineLen).sum % 2 = 0) →
      ∀ sec ∈ padCode nop code, (sec.lines.map lineLen).sum % 2 = 0 := by
  rintro ⟨hzero, hone, hprefix, heven⟩ sec hm
  rw [padCodeMap, List.mem_map] at hm
  obtain ⟨s, hs, rfl⟩ := hm
  have he := heven s hs
  by_cases hnop : nop.length = 1
  · have hpre : labelPrefixZero s.lines := hprefix s hs
    have := lineLen_padSection_prefix nop s.lines [] ⟨hnop, hone s hs, fun _ => hpre⟩
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at this
    simpa [this] using he
  · have := lineLen_padSection_zero nop s.lines [] (hzero hnop s hs)
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at this
    simpa [this] using he

/-- Every section ends at an even position. -/
def evenSectionEnds {width : Nat} [NeZero width] (pos : Nat)
    (code : List (Section (LabLineHOL width))) : Prop :=
  match code with
  | [] => True
  | ⟨_, []⟩ :: rest => pos % 2 = 0 ∧ evenSectionEnds pos rest
  | ⟨k, line :: lines⟩ :: rest => evenSectionEnds (pos + lineLen line) (⟨k, lines⟩ :: rest)
termination_by code.length + (code.map (fun sec => sec.lines.length)).sum
decreasing_by all_goals simp_wf

theorem evenSectionEnds_of_even {width : Nat} [NeZero width]
    (code : List (Section (LabLineHOL width))) (pos : Nat) :
    pos % 2 = 0 → (∀ sec ∈ code, (sec.lines.map lineLen).sum % 2 = 0) →
      evenSectionEnds pos code := by
  induction code generalizing pos with
  | nil => simp [evenSectionEnds]
  | cons sec rest ih =>
    rcases sec with ⟨k, lines⟩
    intro hp hs
    have hrest : ∀ sec ∈ rest, (sec.lines.map lineLen).sum % 2 = 0 :=
      fun s hm => hs s (by simp [hm])
    have h0 : (pos + (lines.map lineLen).sum) % 2 = 0 := by
      have := hs ⟨k, lines⟩ (by simp)
      simp only at this
      omega
    clear hp hs
    induction lines generalizing pos with
    | nil =>
      rw [evenSectionEnds]
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h0
      exact ⟨h0, ih pos h0 hrest⟩
    | cons line lines ihl =>
      rw [evenSectionEnds]
      apply ihl
      simpa [Nat.add_assoc] using h0

end Flapjack.Compiler.Backend.LabToTarget
