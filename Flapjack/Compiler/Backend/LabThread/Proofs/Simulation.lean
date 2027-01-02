module

public import Flapjack.Compiler.Backend.LabThread.Proofs.JumpMap
public import Flapjack.Compiler.Backend.LabProps.CodeSafety
public import Flapjack.Compiler.Backend.LabProps.ClockSupport
public import Flapjack.Compiler.Backend.LabSem.Evaluate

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

section Frame

variable {width : Nat} [NeZero width] {C F : Type}

/-- The same state with other code, other installation data and another clock. -/
def other (code : LabProgHOL width) (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) (s : LabSem.State width C F) :
    LabSem.State width C F :=
  { s with code := code, compile := compile, compileOracle := oracle, clock := clock }

theorem asmInst_other (instruction : HolInst width) (code : LabProgHOL width)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) (s : LabSem.State width C F) :
    asmInst instruction (other code compile oracle clock s) =
      other code compile oracle clock (asmInst instruction s) := by
  cases instruction with
  | skip => rfl
  | const => rfl
  | arith operation =>
    cases operation <;> simp only [asmInst, arithUpd, other, regImm]
    all_goals repeat' first
      | rfl
      | simp_all [binopUpd, updReg, assertState]
      | split
  | mem operator register address =>
    cases operator <;> simp only [asmInst, memOp, memLoad, memStore,
      memLoad32, memStore32, memLoadByte, memStoreByte, memLoadU, other, addrValue]
    all_goals repeat' first
      | rfl
      | simp_all [updReg, updMem, assertState]
      | split
  | fp operation =>
    cases operation <;> simp only [asmInst, fpUpd, other, readFpReg]
    all_goals repeat' first
      | rfl
      | simp_all [updFpReg, updReg, assertState]
      | split

theorem shareMemOp_other (operator : HolMemop) (register : Nat) (address : HolAddr width)
    (code : LabProgHOL width) (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (clock : Nat) (s : LabSem.State width C F) :
    shareMemOp operator register address (other code compile oracle clock s) =
      (shareMemOp operator register address s).map fun
        | (.ret ffi bytes, next) => (.ret ffi bytes, other code compile oracle (clock - 1) next)
        | (.final outcome, next) => (.final outcome, other code compile oracle clock next) := by
  cases operator <;> simp only [shareMemOp, shareMemLoad, shareMemStore, other, addrValue]
  all_goals repeat' first
    | simp_all [incPc, decClock]
    | split

end Frame

section Simulation

variable {width : Nat} [NeZero width] {C F : Type}

/-- What the semantics sees of a run. -/
def outcome (r : MachineResult × LabSem.State width C F) : MachineResult × HolFfiState F :=
  (r.1, r.2.ffi)

/-- What a `Jump` to `target` does. -/
noncomputable def jumpTo (target : Lab) (s : LabSem.State width C F) :
    MachineResult × LabSem.State width C F :=
  match getPcValue target s with
  | none => (.error, s)
  | some pc => evaluate (updPc pc (decClock s))

theorem evaluate_jump (s : LabSem.State width C F) (target : Lab) (w : BitVec width)
    (bytes : List (BitVec 8)) (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.labAsm (.jump target) w bytes len)) :
    evaluate s = jumpTo target s := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h, jumpTo]
  cases getPcValue target s <;> rfl

theorem evaluate_jumpCmp (s : LabSem.State width C F) (comparison : HolCmp) (register : Nat)
    (operand : HolRegImm width) (target : Lab) (w : BitVec width) (bytes : List (BitVec 8))
    (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code =
      some (.labAsm (.jumpCmp comparison register operand target) w bytes len)) :
    evaluate s = match wordSemWordCmp comparison (s.regs register) (regImm operand s) with
      | none => (.error, s)
      | some false => evaluate (incPc (decClock s))
      | some true => jumpTo target s := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h, jumpTo]
  cases wordSemWordCmp comparison (s.regs register) (regImm operand s) with
  | none => rfl
  | some taken => cases taken <;> cases getPcValue target s <;> rfl

theorem evaluate_inst (s : LabSem.State width C F) (instruction : HolInst width)
    (bytes : List (BitVec 8)) (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.asm (.asmi (.inst instruction)) bytes len)) :
    evaluate s = if (asmInst instruction s).failed then (.error, s)
      else evaluate (incPc (decClock (asmInst instruction s))) := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h]

theorem evaluate_shareMem (s : LabSem.State width C F) (operator : HolMemop) (register : Nat)
    (address : HolAddr width) (bytes : List (BitVec 8)) (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.asm (.shareMem operator register address) bytes len)) :
    evaluate s = match shareMemOp operator register address s with
      | none => (.error, s)
      | some (.final outcome, next) => (.halt (.ffiOutcome outcome), next)
      | some (.ret _ _, next) => evaluate { next with
          ioRegs := holShiftSeq 1 next.ioRegs
          ioFpRegs := holShiftSeq 1 next.ioFpRegs } := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h]
  split <;> simp_all

theorem evaluate_locValue (s : LabSem.State width C F) (register a b : Nat) (w : BitVec width)
    (bytes : List (BitVec 8)) (len : Nat) (hclock : s.clock ≠ 0)
    (h : asmFetchAux s.pc s.code = some (.labAsm (.locValue register (.lab a b)) w bytes len)) :
    evaluate s = match locToPc a b s.code with
      | none => (.error, s)
      | some _ => evaluate (incPc (decClock (updReg register (labToLoc (.lab a b)) s))) := by
  rw [evaluate, ite_eq_right hclock]
  simp only [asmFetch, h]
  have hg : getPcValue (.lab a b) s = locToPc a b s.code := rfl
  by_cases hl : getPcValue (.lab a b) s = none
  · rw [ite_eq_left hl, ← hg, hl]
  · obtain ⟨pc, hpc⟩ := Option.ne_none_iff_exists'.mp hl
    rw [ite_eq_right hl, ← hg, hpc]

theorem evaluate_clock_zero (s : LabSem.State width C F) (hclock : s.clock = 0) :
    evaluate s = (.timeOut, s) := by
  rw [evaluate, ite_eq_left hclock]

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

theorem asmInst_frame (instruction : HolInst width) (s : LabSem.State width C F) :
    (asmInst instruction s).compile = s.compile ∧
      (asmInst instruction s).compileOracle = s.compileOracle := by
  have h := asmInst_other instruction s.code s.compile s.compileOracle s.clock s
  have h1 := congrArg State.compile h
  have h2 := congrArg State.compileOracle h
  exact ⟨h1, h2⟩

theorem shareMemOp_frame (operator : HolMemop) (register : Nat) (address : HolAddr width)
    (s s' : LabSem.State width C F) (result : HolFfiResult F)
    (h : shareMemOp operator register address s = some (result, s')) :
    s'.code = s.code ∧ s'.compile = s.compile ∧ s'.compileOracle = s.compileOracle := by
  have h1 := shareMemOp_other operator register address s.code s.compile s.compileOracle s.clock s
  have h2 : other s.code s.compile s.compileOracle s.clock s = s := rfl
  rw [h2, h] at h1
  cases result <;> simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
  all_goals
    have h3 := congrArg State.code h1.2
    have h4 := congrArg State.compile h1.2
    have h5 := congrArg State.compileOracle h1.2
    exact ⟨h3, h4, h5⟩

/-- Unfold one step on both sides of `threadJumps_simulation`. -/
local macro "unfold_both " hclock:ident hfetch:ident hat:ident : tactic => `(tactic| (
  conv => enter [1, extra, 2]; rw [evaluate]
  conv => enter [1, extra, 1]; rw [evaluate]
  simp only [asmFetch, other, Nat.add_eq_zero_iff, $hclock:ident, $hfetch:ident, $hat:ident,
    false_and, ↓reduceIte, Option.map_none, Option.map_some]))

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
  | none => unfold_both hclock hfetch hat; exact ⟨0, rfl⟩
  | some line =>
    have hats : asmFetchAux t.pc (threadJumps t.code) =
        some (threadLine (jumpMap t.code) line) := by rw [hfetch, hat]; rfl
    cases line with
    | label => unfold_both hclock hfetch hat; exact ⟨0, rfl⟩
    | asm instruction bytes len =>
      cases instruction with
      | asmi instruction =>
        cases instruction with
        | inst instruction =>
          have hs := evaluate_inst (other (threadJumps t.code) compile oracle t.clock t)
            instruction bytes len hclock hats
          have ht := fun extra => evaluate_inst
            (other t.code t.compile t.compileOracle (t.clock + extra) t)
            instruction bytes len (hpos extra) hat
          simp only [asmInst_other] at hs ht
          obtain ⟨extra, h⟩ := next (incPc (decClock (asmInst instruction t)))
            (asmInstConsts instruction t).2.1
            (by simp [incPc, decClock, (asmInstConsts instruction t).2.2.1])
          cases hfail : (asmInst instruction t).failed with
          | true =>
            have hf : ∀ c f o k, (other c f o k (asmInst instruction t)).failed = true :=
              fun _ _ _ _ => hfail
            simp only [hf, ↓reduceIte] at hs ht
            exact ⟨0, by rw [hs]; exact (congrArg outcome (ht 0)).trans rfl⟩
          | false =>
            have hf : ∀ c f o k, (other c f o k (asmInst instruction t)).failed = false :=
              fun _ _ _ _ => hfail
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hs ht
            have h2 := asmInstConsts instruction t
            have h3 := asmInst_frame instruction t
            refine ⟨extra, ?_⟩
            rw [hs]
            refine (congrArg outcome (ht extra)).trans (Eq.trans ?_ h)
            simp only [incPc, decClock, other, h2.2.1, h3]
        | jumpReg register =>
          unfold_both hclock hfetch hat
          simp only [threadLine]
          cases t.regs register with
          | word => exact ⟨0, rfl⟩
          | loc a b =>
            simp only [hloc]
            cases locToPc a b t.code with
            | none => exact ⟨0, rfl⟩
            | some pc => exact next (updPc pc (decClock t)) rfl rfl
        | _ => unfold_both hclock hfetch hat; exact ⟨0, rfl⟩
      | cbw r1 r2 =>
        unfold_both hclock hfetch hat
        simp only [threadLine]
        cases t.regs r1 with
        | loc => exact ⟨0, rfl⟩
        | word address =>
          cases t.regs r2 with
          | loc => exact ⟨0, rfl⟩
          | word value =>
            simp only
            cases wordSemBufferWrite t.codeBuffer address (value.setWidth 8) with
            | none => exact ⟨0, rfl⟩
            | some buffer =>
              exact next (incPc (decClock { t with codeBuffer := buffer })) rfl rfl
      | shareMem operator register address =>
        have hs := evaluate_shareMem (other (threadJumps t.code) compile oracle t.clock t)
          operator register address bytes len hclock hats
        have ht := fun extra => evaluate_shareMem
          (other t.code t.compile t.compileOracle (t.clock + extra) t)
          operator register address bytes len (hpos extra) hat
        simp only [shareMemOp_other] at hs ht
        cases hm : shareMemOp operator register address t with
        | none =>
          simp only [hm, Option.map_none] at hs ht
          exact ⟨0, by rw [hs]; exact (congrArg outcome (ht 0)).trans rfl⟩
        | some result =>
          rcases result with ⟨result, t'⟩
          cases result with
          | final =>
            simp only [hm, Option.map_some] at hs ht
            exact ⟨0, by rw [hs]; exact (congrArg outcome (ht 0)).trans rfl⟩
          | ret ffi returned =>
            simp only [hm, Option.map_some] at hs ht
            obtain ⟨h1, h2, h3⟩ := shareMemOp_frame operator register address t t' _ hm
            obtain ⟨extra, h⟩ := next { t' with
              ioRegs := holShiftSeq 1 t'.ioRegs
              ioFpRegs := holShiftSeq 1 t'.ioFpRegs } h1
              (shareMemOp_ret_clock operator register address t t' ffi returned hm)
            refine ⟨extra, ?_⟩
            rw [hs]
            refine (congrArg outcome (ht extra)).trans (Eq.trans ?_ h)
            simp only [other, h1, h2, h3]
    | labAsm instruction w bytes len =>
      cases instruction with
      | install => exact absurd hat (hno _ _ _ _)
      | halt =>
        unfold_both hclock hfetch hat
        simp only [threadLine]
        cases t.regs t.ptrReg with
        | loc => exact ⟨0, rfl⟩
        | word value => exact ⟨0, by simp only; split <;> rfl⟩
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
      | locValue register target =>
        rcases target with ⟨a, b⟩
        have hs := evaluate_locValue (other (threadJumps t.code) compile oracle t.clock t)
          register a b w bytes len hclock hats
        have ht := fun extra => evaluate_locValue { t with clock := t.clock + extra }
          register a b w bytes len (hpos extra) hat
        have hl : locToPc a b (other (threadJumps t.code) compile oracle t.clock t).code =
          locToPc a b t.code := hloc a b
        rw [hl] at hs
        rw [hs]
        simp only [ht]
        cases locToPc a b t.code with
        | none => exact ⟨0, rfl⟩
        | some => exact next (incPc (decClock (updReg register (labToLoc (.lab a b)) t))) rfl rfl
      | call target =>
        unfold_both hclock hfetch hat
        rcases target with ⟨a, b⟩
        have hret : getLabAfter (resultWidth := width) t.pc (threadJumps t.code) =
            getLabAfter t.pc t.code := getLabAfter_mapLines hkeep t.pc t.code
        simp only [threadLine, getPcValue, hloc, getRetLoc, hret]
        cases locToPc a b t.code with
        | none => exact ⟨0, rfl⟩
        | some pc =>
          cases getLabAfter (resultWidth := width) t.pc t.code with
          | none => exact ⟨0, rfl⟩
          | some location =>
            exact next (updPc pc (decClock (updReg t.linkReg location t))) rfl rfl
      | callFFI function =>
        unfold_both hclock hfetch hat
        simp only [threadLine, hloc]
        cases t.regs t.lenReg with
        | loc => exact ⟨0, rfl⟩
        | word length =>
        cases t.regs t.ptrReg with
        | loc => exact ⟨0, rfl⟩
        | word start =>
        cases t.regs t.len2Reg with
        | loc => exact ⟨0, rfl⟩
        | word length2 =>
        cases t.regs t.ptr2Reg with
        | loc => exact ⟨0, rfl⟩
        | word start2 =>
        cases t.regs t.linkReg with
        | word => exact ⟨0, rfl⟩
        | loc a b =>
        simp only
        cases readBytearrayWordHOL start length.toNat
            (memLoadByteAuxExact t.memory t.memDomain t.be) with
        | none => exact ⟨0, rfl⟩
        | some configuration =>
        cases readBytearrayWordHOL start2 length2.toNat
            (memLoadByteAuxExact t.memory t.memDomain t.be) with
        | none => exact ⟨0, rfl⟩
        | some bytes =>
        cases locToPc a b t.code with
        | none => exact ⟨0, rfl⟩
        | some pc =>
        simp only
        cases callFFIHOL t.ffi (.extCall function) configuration bytes with
        | final => exact ⟨0, rfl⟩
        | ret ffi returned =>
          exact next { t with
            memory := writeBytearrayExact start2 returned t.memory t.memDomain t.be
            ffi := ffi
            ioRegs := holShiftSeq 1 t.ioRegs
            ioFpRegs := holShiftSeq 1 t.ioFpRegs
            regs := fun r => getRegValue (t.ioRegs 0 (.extCall function) r)
              (t.regs r) WordLocW.word
            fpRegs := fun r => t.ioFpRegs 0 r
            pc := pc
            clock := t.clock - 1 } rfl rfl

end Simulation

end Flapjack.Compiler.Backend.LabThread
