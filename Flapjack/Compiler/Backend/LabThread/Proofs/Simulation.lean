module

public import Flapjack.Compiler.Backend.LabThread.Proofs.JumpMap
public import Flapjack.Compiler.Backend.LabProps.CodeSafety
public import Flapjack.Compiler.Backend.LabProps.OtherCode

@[expose] public section

/-!
# The threaded code does what the code did

`threadJumps_simulation`: with some more clock, for the `Jump`s that are no longer executed,
the old code has the same result and the same FFI state. The code must not install code.
-/

namespace Flapjack.Compiler.Backend.LabThread

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

section Navigation

variable {width : Nat} [NeZero width]

/-- Labels stay, and nothing becomes a label. -/
def KeepsLabels (change : CodeLine width → CodeLine width) : Prop :=
  ∀ line, (isLabelHOL line = true → change line = line) ∧ isLabelHOL (change line) = isLabelHOL line

theorem threadLine_keepsLabels (jumps : JumpMap) :
    KeepsLabels (threadLine (width := width) jumps) := by
  intro line
  cases line with
  | label => exact ⟨fun _ => rfl, rfl⟩
  | asm => exact ⟨fun _ => rfl, rfl⟩
  | labAsm instruction => cases instruction <;> exact ⟨fun h => by simp [isLabelHOL] at h, rfl⟩

theorem asmFetchAux_mapLines {change : CodeLine width → CodeLine width}
    (hc : KeepsLabels change) (pc : Nat) (code : LabProgHOL width) :
    asmFetchAux pc (mapLines change code) = (asmFetchAux pc code).map change := by
  induction code generalizing pc with
  | nil => simp [mapLines, asmFetchAux]
  | cons sec rest ih =>
    rcases sec with ⟨k, lines⟩
    induction lines generalizing pc with
    | nil => simpa [mapLines, asmFetchAux] using ih pc
    | cons line lines ihl =>
      simp only [mapLines, List.map_cons] at ihl ⊢
      rw [asmFetchAux, asmFetchAux, (hc line).2]
      split
      · exact ihl pc
      · split
        · rfl
        · exact ihl (pc - 1)

theorem locToPc_mapLines {change : CodeLine width → CodeLine width}
    (hc : KeepsLabels change) (s l : Nat) (code : LabProgHOL width) :
    locToPc s l (mapLines change code) = locToPc s l code := by
  induction code with
  | nil => simp [mapLines]
  | cons sec rest ih =>
    rcases sec with ⟨k, lines⟩
    induction lines with
    | nil =>
      simp only [mapLines, List.map_cons, List.map_nil] at ih ⊢
      rw [locToPc, locToPc]
      simp only [ih]
    | cons line lines ihl =>
      simp only [mapLines, List.map_cons] at ihl ⊢
      cases line with
      | label a b n =>
        rw [(hc (.label a b n)).1 rfl, locToPc, locToPc]
        simp only [ihl]
      | asm x y z =>
        have h := (hc (.asm x y z)).2
        generalize change (.asm x y z) = line' at h
        cases line' with
        | label => simp [isLabelHOL] at h
        | _ => rw [locToPc, locToPc] <;> simp [isLabelHOL, ihl]
      | labAsm x y z w =>
        have h := (hc (.labAsm x y z w)).2
        generalize change (.labAsm x y z w) = line' at h
        cases line' with
        | label => simp [isLabelHOL] at h
        | _ => rw [locToPc, locToPc] <;> simp [isLabelHOL, ihl]

theorem nextLabel_mapLines {resultWidth : Nat} [NeZero resultWidth]
    {change : CodeLine width → CodeLine width} (hc : KeepsLabels change) (code : LabProgHOL width) :
    nextLabel (resultWidth := resultWidth) (mapLines change code) =
      nextLabel (resultWidth := resultWidth) code := by
  induction code with
  | nil => simp [mapLines]
  | cons sec rest ih =>
    rcases sec with ⟨k, lines⟩
    induction lines with
    | nil => simpa [mapLines, nextLabel] using ih
    | cons line lines ihl =>
      simp only [mapLines, List.map_cons] at ihl ⊢
      cases line with
      | label a b n => rw [(hc (.label a b n)).1 rfl, nextLabel, nextLabel]
      | asm x y z =>
        have h := (hc (.asm x y z)).2
        generalize change (.asm x y z) = line' at h
        cases line' with
        | label => simp [isLabelHOL] at h
        | _ => rw [nextLabel, nextLabel] <;> simp [ihl]
      | labAsm x y z w =>
        have h := (hc (.labAsm x y z w)).2
        generalize change (.labAsm x y z w) = line' at h
        cases line' with
        | label => simp [isLabelHOL] at h
        | _ => rw [nextLabel, nextLabel] <;> simp [ihl]

theorem getLabAfter_mapLines {resultWidth : Nat} [NeZero resultWidth]
    {change : CodeLine width → CodeLine width} (hc : KeepsLabels change) (pc : Nat)
    (code : LabProgHOL width) :
    getLabAfter (resultWidth := resultWidth) pc (mapLines change code) =
      getLabAfter (resultWidth := resultWidth) pc code := by
  induction code generalizing pc with
  | nil => simp [mapLines]
  | cons sec rest ih =>
    rcases sec with ⟨k, lines⟩
    induction lines generalizing pc with
    | nil => simpa [mapLines, getLabAfter] using ih pc
    | cons line lines ihl =>
      have hn := nextLabel_mapLines (resultWidth := resultWidth) hc (⟨k, lines⟩ :: rest)
      simp only [mapLines, List.map_cons] at ihl hn ⊢
      rw [getLabAfter, getLabAfter, (hc line).2, hn]
      simp only [ihl]

end Navigation

section Simulation

variable {width : Nat} [NeZero width] {C F : Type}

/-- Skipping a chain of `Jump`s saves some clock and changes nothing else. -/
theorem reaches_jumpTo {code : LabProgHOL width} {first last : Lab} (h : Reaches code first last) :
    ∃ extra, ∀ (s : LabSem.State width C F), s.code = code → s.clock ≠ 0 →
      outcome (jumpTo first { s with clock := s.clock + extra }) = outcome (jumpTo last s) := by
  induction h with
  | refl => exact ⟨0, fun s _ _ => rfl⟩
  | @step sectionId labelId pc next last hpc hat _ ih =>
    obtain ⟨extra, ih⟩ := ih
    obtain ⟨w, bytes, len, hat⟩ := hat
    refine ⟨extra + 1, fun s hcode hclock => ?_⟩
    rw [← ih s hcode hclock]
    subst hcode
    have h1 : jumpTo (.lab sectionId labelId) { s with clock := s.clock + (extra + 1) } =
        evaluate { s with pc := pc, clock := s.clock + extra } := by
      simp only [jumpTo, getPcValue, hpc]
      rfl
    have h2 : evaluate { s with pc := pc, clock := s.clock + extra } =
        jumpTo next { s with pc := pc, clock := s.clock + extra } :=
      evaluate_jump _ next w bytes len (by simp; omega) hat
    rw [h1, h2]
    unfold jumpTo
    cases next with
    | lab a b =>
      simp only [getPcValue]
      cases locToPc a b s.code <;> rfl

theorem threadJumps_simulation (n : Nat) : ∀ (t : LabSem.State width C F)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width), t.clock = n → noInstall t.code →
    ∃ extra, outcome (evaluate { t with clock := t.clock + extra }) =
      outcome (evaluate (other (threadJumps t.code) compile oracle t.clock t)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro t compile oracle hn hno
  subst hn
  by_cases hclock : t.clock = 0
  · refine ⟨0, ?_⟩
    have h1 := evaluate_clock_zero { t with clock := t.clock + 0 } hclock
    have h2 := evaluate_clock_zero (other (threadJumps t.code) compile oracle t.clock t) hclock
    rw [h1, h2]
    rfl
  have hkeep := threadLine_keepsLabels (width := width) (jumpMap t.code)
  have hloc : ∀ a b, locToPc a b (threadJumps t.code) = locToPc a b t.code :=
    fun a b => locToPc_mapLines hkeep a b t.code
  -- one step of both, with the clock that the rest needs
  have next : ∀ t' : LabSem.State width C F, t'.code = t.code → t'.clock = t.clock - 1 →
      ∃ extra, outcome (evaluate { t' with clock := t.clock + extra - 1 }) =
        outcome (evaluate (other (threadJumps t.code) compile oracle (t.clock - 1) t')) := by
    intro t' hcode hc
    obtain ⟨extra, h⟩ := ih (t.clock - 1) (by omega) t' compile oracle hc (hcode ▸ hno)
    refine ⟨extra, ?_⟩
    have hk : t.clock + extra - 1 = t'.clock + extra := by omega
    rw [hk, h, hcode, hc]
  have jump : ∀ target : Lab, ∃ extra,
      outcome (jumpTo target { t with clock := t.clock + extra }) =
        outcome (jumpTo (finalTarget (jumpMap t.code) target)
          (other (threadJumps t.code) compile oracle t.clock t)) := by
    intro target
    obtain ⟨e1, h1⟩ := reaches_jumpTo (C := C) (F := F) (finalTarget_reaches t.code target)
    generalize finalTarget (jumpMap t.code) target = last at h1 ⊢
    rcases last with ⟨a, b⟩
    cases hpc : locToPc a b t.code with
    | none =>
      refine ⟨e1, (h1 t rfl hclock).trans ?_⟩
      simp only [jumpTo, getPcValue, other, hloc, hpc]
      rfl
    | some pc =>
      obtain ⟨e2, h2⟩ := next (updPc pc (decClock t)) rfl rfl
      refine ⟨e1 + e2, ?_⟩
      have h3 := h1 { t with clock := t.clock + e2 } rfl (by simp; omega)
      have : t.clock + (e1 + e2) = t.clock + e2 + e1 := by omega
      rw [this]
      refine h3.trans ?_
      simp only [jumpTo, getPcValue, other, hloc, hpc]
      exact h2
  have hfetch : asmFetchAux t.pc (threadJumps t.code) =
      (asmFetchAux t.pc t.code).map (threadLine (jumpMap t.code)) :=
    asmFetchAux_mapLines hkeep t.pc t.code
  have hpos : ∀ extra, { t with clock := t.clock + extra }.clock ≠ 0 :=
    fun extra => by simp only [ne_eq]; omega
  cases hat : asmFetchAux t.pc t.code with
  | none =>
    refine ⟨0, ?_⟩
    have h1 := evaluate_none { t with clock := t.clock + 0 } (hpos 0) hat
    have h2 := evaluate_none (other (threadJumps t.code) compile oracle t.clock t) hclock
      (by simp only [other, hfetch, hat, Option.map_none])
    rw [h1, h2]
    rfl
  | some line =>
    have hats : asmFetchAux t.pc (threadJumps t.code) =
        some (threadLine (jumpMap t.code) line) := by rw [hfetch, hat]; rfl
    have same : threadLine (jumpMap t.code) line = line →
        ∃ extra, outcome (evaluate { t with clock := t.clock + extra }) =
          outcome (evaluate (other (threadJumps t.code) compile oracle t.clock t)) := by
      intro h
      rw [h] at hats
      exact step_same t (threadJumps t.code) compile oracle hclock hat hats
        (fun w bytes len h => hno _ _ _ _ (h ▸ hat)) hloc
        (getLabAfter_mapLines hkeep t.pc t.code) (fun t' hstep _ => next t' hstep.code hstep.clock)
    cases line with
    | label => exact same rfl
    | asm => exact same rfl
    | labAsm instruction w bytes len =>
      cases instruction with
      | jump target =>
        obtain ⟨extra, h⟩ := jump target
        have ht := evaluate_jump { t with clock := t.clock + extra } target w bytes len
          (hpos extra) hat
        have hs := evaluate_jump (other (threadJumps t.code) compile oracle t.clock t)
          (finalTarget (jumpMap t.code) target) w bytes len hclock hats
        exact ⟨extra, by rw [ht, hs]; exact h⟩
      | jumpCmp comparison register operand target =>
        have hs := evaluate_jumpCmp (other (threadJumps t.code) compile oracle t.clock t)
          comparison register operand (finalTarget (jumpMap t.code) target) w bytes len hclock hats
        have ht := fun extra => evaluate_jumpCmp { t with clock := t.clock + extra }
          comparison register operand target w bytes len (hpos extra) hat
        have hr : ∀ s' : LabSem.State width C F, s'.regs = t.regs →
            regImm operand s' = regImm operand t := by
          intro s' h; cases operand <;> simp only [regImm, h]
        rw [hr (other (threadJumps t.code) compile oracle t.clock t) rfl] at hs
        simp only [fun extra => hr { t with clock := t.clock + extra } rfl] at ht
        rw [hs]
        simp only [ht]
        show ∃ extra, _ = outcome (match wordSemWordCmp comparison (t.regs register)
          (regImm operand t) with | none => _ | some false => _ | some true => _)
        cases wordSemWordCmp comparison (t.regs register) (regImm operand t) with
        | none => exact ⟨0, rfl⟩
        | some taken =>
          cases taken with
          | false => exact next (incPc (decClock t)) rfl rfl
          | true => exact jump target
      | _ => exact same rfl

end Simulation

end Flapjack.Compiler.Backend.LabThread
