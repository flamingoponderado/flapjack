module

public import Flapjack.Compiler.Backend.LabThread
public import Flapjack.Compiler.Backend.LabSem.Navigation

@[expose] public section

/-!
# What the map of jumps says about the code

`follow_reaches`: from the old target of a jump, the new one is reached by executing
`Jump`s only.
-/

namespace Flapjack.Compiler.Backend.LabThread

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

/-- The instruction at a position is a `Jump` to `target`. -/
def JumpAt {width : Nat} [NeZero width] (code : LabProgHOL width) (pc : Nat) (target : Lab) : Prop :=
  ∃ w bytes len, asmFetchAux pc code = some (.labAsm (.jump target) w bytes len)

/-- From the first label the second is reached by `Jump`s only. -/
inductive Reaches {width : Nat} [NeZero width] (code : LabProgHOL width) : Lab → Lab → Prop
  | refl (target : Lab) : Reaches code target target
  | step {sectionId labelId pc : Nat} {next last : Lab} :
      locToPc sectionId labelId code = some pc → JumpAt code pc next → Reaches code next last →
      Reaches code (.lab sectionId labelId) last

theorem find_note (jumps : JumpMap) (s l s' l' : Nat) (target : Option Lab) :
    (jumps.note s l target).find s' l' = if s' = s ∧ l' = l then target else jumps.find s' l' := by
  unfold JumpMap.note JumpMap.find
  by_cases hs : s' = s
  · subst hs
    rw [sptLookup_sptInsert_same]
    by_cases hl : l' = l
    · subst hl
      simp [sptLookup_sptInsert_same]
    · simp only [true_and, hl, ↓reduceIte]
      rw [sptLookup_sptInsert_ne _ _ _ _ hl]
      cases sptLookup s' jumps <;> simp
  · rw [sptLookup_sptInsert_ne _ _ _ _ hs]
    simp [hs]

/-- The map is right for a piece of code, and so is the note on its first instruction. -/
private def Right {width : Nat} [NeZero width] (code : LabProgHOL width)
    (acc : JumpMap × Option Lab) : Prop :=
  (∀ s l target, acc.1.find s l = some target →
    l ≠ 0 ∧ ∃ pc, locToPc s l code = some pc ∧ JumpAt code pc target) ∧
  (∀ target, acc.2 = some target → JumpAt code 0 target)

private theorem right_line {width : Nat} [NeZero width] (k : Nat) (line : LabLineHOL width)
    (lines : List (LabLineHOL width)) (rest : LabProgHOL width) (acc : JumpMap × Option Lab)
    (h : Right (⟨k, lines⟩ :: rest) acc) : Right (⟨k, line :: lines⟩ :: rest) (noteLine line acc) := by
  have step : ∀ (hl : isLabelHOL line = false) (s l : Nat) (target : Lab),
      acc.1.find s l = some target →
      l ≠ 0 ∧ ∃ pc, locToPc s l (⟨k, line :: lines⟩ :: rest) = some pc ∧
        JumpAt (⟨k, line :: lines⟩ :: rest) pc target := by
    intro hl s l target hf
    obtain ⟨hne, pc, hpc, w, bytes, len, hat⟩ := h.1 s l target hf
    refine ⟨hne, pc + 1, ?_, w, bytes, len, ?_⟩
    · cases line with
      | label => simp [isLabelHOL] at hl
      | asm => rw [locToPc] <;> simp [hne, isLabelHOL, hpc]
      | labAsm => rw [locToPc] <;> simp [hne, isLabelHOL, hpc]
    · rw [asmFetchAux]
      simpa [hl] using hat
  cases line with
  | label a b len =>
    have hfetch : ∀ pc, asmFetchAux pc (⟨k, .label a b len :: lines⟩ :: rest) =
        asmFetchAux pc (⟨k, lines⟩ :: rest) := by
      intro pc; rw [asmFetchAux]; simp [isLabelHOL]
    refine ⟨?_, ?_⟩
    · intro s l target hf
      have old : acc.1.find s l = some target → ¬(s = a ∧ l = b) ∨ b = 0 →
          l ≠ 0 ∧ ∃ pc, locToPc s l (⟨k, .label a b len :: lines⟩ :: rest) = some pc ∧
            JumpAt (⟨k, .label a b len :: lines⟩ :: rest) pc target := by
        intro hf hn
        obtain ⟨hne, pc, hpc, w, bytes, n, hat⟩ := h.1 s l target hf
        refine ⟨hne, pc, ?_, w, bytes, n, by rw [hfetch]; exact hat⟩
        rw [locToPc]
        have : ¬(a = s ∧ b = l) := by
          rintro ⟨rfl, rfl⟩
          rcases hn with hn | hn
          · exact hn ⟨rfl, rfl⟩
          · exact hne hn
        have hb : (a == s && b == l) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases ha : a = s
          · exact Or.inr fun hbl => this ⟨ha, hbl⟩
          · exact Or.inl ha
        simp [hne, hb, isLabelHOL, hpc]
      simp only [noteLine] at hf
      by_cases hb : b = 0
      · rw [ite_eq_left hb] at hf
        exact old hf (Or.inr hb)
      · rw [ite_eq_right hb, find_note] at hf
        by_cases he : s = a ∧ l = b
        · rw [ite_eq_left he] at hf
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hb, 0, ?_, ?_⟩
          · rw [locToPc]; simp [hb]
          · obtain ⟨w, bytes, n, hat⟩ := h.2 target hf
            exact ⟨w, bytes, n, by rw [hfetch]; exact hat⟩
        · rw [ite_eq_right he] at hf
          exact old hf (Or.inl he)
    · intro target ht
      obtain ⟨w, bytes, n, hat⟩ := h.2 target ht
      exact ⟨w, bytes, n, by rw [hfetch]; exact hat⟩
  | asm instruction bytes len =>
    exact ⟨step rfl, fun target ht => by simp [noteLine] at ht⟩
  | labAsm instruction w bytes len =>
    cases instruction with
    | jump target' =>
      refine ⟨step rfl, fun target ht => ?_⟩
      simp only [noteLine, Option.some.injEq] at ht
      subst ht
      exact ⟨w, bytes, len, by rw [asmFetchAux]; simp [isLabelHOL]⟩
    | _ => exact ⟨step rfl, fun target ht => by simp [noteLine] at ht⟩

private theorem right_section {width : Nat} [NeZero width] (k : Nat)
    (lines : List (LabLineHOL width)) (rest : LabProgHOL width) (jumps : JumpMap)
    (h : ∀ s l target, jumps.find s l = some target →
      l ≠ 0 ∧ ∃ pc, locToPc s l rest = some pc ∧ JumpAt rest pc target) :
    Right (⟨k, lines⟩ :: rest) (lines.foldr noteLine (jumps, none)) := by
  induction lines with
  | nil =>
    refine ⟨fun s l target hf => ?_, by simp⟩
    obtain ⟨hne, pc, hpc, w, bytes, len, hat⟩ := h s l target hf
    refine ⟨hne, pc, by rw [locToPc]; simpa [hne] using hpc, w, bytes, len, ?_⟩
    rw [asmFetchAux]; exact hat
  | cons line lines ih => exact right_line k line lines rest _ ih

theorem jumpMap_right {width : Nat} [NeZero width] (code : LabProgHOL width) (s l : Nat)
    (target : Lab) (hf : (jumpMap code).find s l = some target) :
    ∃ pc, locToPc s l code = some pc ∧ JumpAt code pc target := by
  suffices ∀ s l target, (jumpMap code).find s l = some target →
      l ≠ 0 ∧ ∃ pc, locToPc s l code = some pc ∧ JumpAt code pc target from (this s l target hf).2
  clear hf s l target
  induction code with
  | nil => intro s l target hf; simp [jumpMap, JumpMap.find] at hf
  | cons sec rest ih =>
    rcases sec with ⟨k, lines⟩
    exact (right_section k lines rest (jumpMap rest) ih).1

theorem follow_reaches {width : Nat} [NeZero width] (code : LabProgHOL width) (bound : Nat)
    (first last : Lab) (h : follow (jumpMap code) bound first = some last) :
    Reaches code first last := by
  induction bound generalizing first with
  | zero => simp [follow] at h
  | succ bound ih =>
    rcases first with ⟨s, l⟩
    simp only [follow] at h
    cases hf : (jumpMap code).find s l with
    | none =>
      simp only [hf, Option.some.injEq] at h
      subst h
      exact .refl _
    | some target =>
      simp only [hf] at h
      obtain ⟨pc, hpc, hat⟩ := jumpMap_right code s l target hf
      exact .step hpc hat (ih target h)

theorem finalTarget_reaches {width : Nat} [NeZero width] (code : LabProgHOL width) (target : Lab) :
    Reaches code target (finalTarget (jumpMap code) target) := by
  unfold finalTarget
  cases h : follow (jumpMap code) 32 target with
  | none => exact .refl _
  | some last => exact follow_reaches code 32 target last h

end Flapjack.Compiler.Backend.LabThread
