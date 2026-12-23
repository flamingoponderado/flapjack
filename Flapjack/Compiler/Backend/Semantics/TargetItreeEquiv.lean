module

public import Flapjack.Compiler.Backend.Semantics.TargetItreeProps
public import Flapjack.Compiler.Backend.Semantics.TargetSem.MachineSem
public import Flapjack.EvaluateProps
public import Flapjack.Misc.LprefixLub
public import Flapjack.Misc.LList

@[expose] public section

/-!
# `target_itreeEquivScript`: the target machine semantics via itrees

Counterpart of
`cakeml/compiler/backend/semantics/target_itreeEquivScript.sml`.
-/

namespace Flapjack

open Classical
open Flapjack.Compiler.Encoders.Asm
open Flapjack.AltSemantics
open Flapjack.Basis.Pure.MlString

/-- HOL `evaluate'_def` (`target_itreeEquivScript.sml:15-117`): the clocked
    target semantics carrying the final machine configuration alongside the
    result, state and FFI state. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_def" 15 (words_as_type_indexed_bitvec)]
noncomputable def holEvaluate' {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ) :
    Nat → state →
      MachineResult × MachineConfig width state projection × state × HolFfiState σ
  | 0, ms => (.timeOut, mc, ms, ffi)
  | k + 1, ms =>
      let pc := mc.target.getPc ms
      if mc.progAddresses pc ∧ pc ∉ mc.ffiEntryPcs then
        if encodedBytesInMemHOL mc.target.config pc (mc.target.getByte ms)
            mc.progAddresses then
          let ms1 := mc.target.next ms
          let (ms2, newOracle) := applyOracleHOL mc.nextInterfer ms1
          let mc' := { mc with nextInterfer := newOracle }
          if ([ms, ms1, ms2].all mc'.target.stateOk) = true ∧
              (∀ x, ¬ mc'.progAddresses x →
                mc'.target.getByte ms1 x = mc'.target.getByte ms x) then
            holEvaluate' mc' ffi k ms2
          else (.error, mc', ms, ffi)
        else (.error, mc, ms, ffi)
      else if pc = mc.haltPc then
        (.halt (if mc.target.getReg ms mc.ptrReg = 0 then .success
          else .resourceLimitHit), mc, ms, ffi)
      else if pc = mc.ccachePc then
        let (ms1, newOracle) := applyOracleHOL mc.ccacheInterfer
          (mc.target.getReg ms mc.ptrReg, mc.target.getReg ms mc.lenReg, ms)
        let mc' := { mc with ccacheInterfer := newOracle }
        holEvaluate' mc' ffi k ms1
      else
        match Misc.findIndex pc mc.ffiEntryPcs 0 with
        | none => (.error, mc, ms, ffi)
        | some index =>
          let name := holEl index mc.ffiNames
          let finish := fun result : HolFfiResult σ =>
            match result with
            | .final event => (.halt (.ffiOutcome event), mc, ms, ffi)
            | .ret newFfi newBytes =>
              let (ms1, newOracle) :=
                applyOracleHOL mc.ffiInterfer (index, newBytes, ms)
              let mc' := { mc with ffiInterfer := newOracle }
              holEvaluate' mc' newFfi k ms1
          match name with
          | .sharedMem op =>
            match sptAListLookup index mc.mmioInfo with
            | none => (.error, mc, ms, ffi)
            | some (nb, address, reg, returnPc) =>
              match address with
              | .addr r off =>
                let ad := mc.target.getReg ms r + off
                match op with
                | .mappedRead =>
                  if (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
                      mc.sharedAddresses ad ∧
                      isValidMappedRead pc nb address reg returnPc mc.target ms
                        mc.progAddresses then
                    finish (callFFIHOL ffi name [nb] (HolByte.wordToBytes ad false))
                  else (.error, mc, ms, ffi)
                | .mappedWrite =>
                  if (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
                      mc.sharedAddresses ad ∧
                      isValidMappedWrite pc nb address reg returnPc mc.target ms
                        mc.progAddresses then
                    let w := mc.target.getReg ms reg
                    finish (callFFIHOL ffi name [nb]
                      ((if nb = 0 then HolByte.wordToBytes w false
                        else HolByte.wordToBytesAux nb.toNat w false) ++
                        HolByte.wordToBytes ad false))
                  else (.error, mc, ms, ffi)
          | .extCall _ =>
            match sptAListLookup index mc.mmioInfo with
            | some _ => (.error, mc, ms, ffi)
            | none =>
              match readFfiBytearraysHOL mc ms with
              | (some bytes, some bytes2) =>
                finish (callFFIHOL ffi name bytes bytes2)
              | _ => (.error, mc, ms, ffi)

/-- HOL `evaluate'_0` (`target_itreeEquivScript.sml:119-123`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_0" 119 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_zero {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) :
    holEvaluate' mc ffi 0 ms = (.timeOut, mc, ms, ffi) := rfl

/-- HOL `halt_rel_def` (`target_itreeEquivScript.sml:368-372`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "halt_rel_def" 368]
def holHaltRel : TargetItreeResult → HolOutcome → Prop
  | .termination, h => h = .success
  | .outOfMemory, h => h = .resourceLimitHit
  | .error, _ => False
  | .finalFFI _ _, _ => False

/-- HOL `halt_rel_alt_def` (`target_itreeEquivScript.sml:374`, `[local]`): the
    alternative presentation of `halt_rel`, with the FFI outcome wildcard as
    the universally quantified `_0` of the typed capture. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "halt_rel_alt_def" 374]
theorem holHaltRel_alt_def (h : TargetItreeResult) (_0 : HolFinalEvent) :
    (holHaltRel h .success ↔ h = .termination) ∧
      (holHaltRel h .resourceLimitHit ↔ h = .outOfMemory) ∧
      (holHaltRel h (.ffiOutcome _0) ↔ False) := by
  cases h with
  | termination => simp [holHaltRel]
  | outOfMemory => simp [holHaltRel]
  | error => simp [holHaltRel]
  | finalFFI e o => simp [holHaltRel]

/-- HOL `halt_rel_imps` (`target_itreeEquivScript.sml:382`, `[local]`): a
    halted relation never relates `Error` or `FinalFFI`. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "halt_rel_imps" 382]
theorem holHaltRel_imps (r : TargetItreeResult) (h : HolOutcome)
    (hrel : holHaltRel r h) :
    r ≠ .error ∧
      ∀ (p : HolFfiName × List (BitVec 8) × List (BitVec 8))
        (out : HolFfiOutcome), r ≠ .finalFFI p out := by
  cases r with
  | termination => simp
  | outOfMemory => simp
  | error => simp [holHaltRel] at hrel
  | finalFFI p o => simp [holHaltRel] at hrel


private theorem listAll3_iff {α : Type} (p : α → Bool) (a b c : α) :
    ([a, b, c].all p = true) ↔ (p a = true ∧ p b = true ∧ p c = true) := by
  simp [List.all_cons, List.all_nil]

set_option maxHeartbeats 800000 in
/-- HOL `evaluate_evaluate'` (`target_itreeEquivScript.sml:125-132`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate_evaluate'" 125 (words_as_type_indexed_bitvec)]
theorem holEvaluate_evaluate' {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (k : Nat) (ms : state) :
    evaluateTargetHOL mc ffi k ms =
      (fun p : MachineResult × MachineConfig width state projection ×
          state × HolFfiState σ => (p.1, p.2.2.1, p.2.2.2))
        (holEvaluate' mc ffi k ms) := by
  induction k generalizing mc ffi ms with
  | zero => rfl
  | succ k ih =>
      simp only [holEvaluate', evaluateTargetHOL, ih, listAll3_iff, and_assoc]
      by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
          mc.target.getPc ms ∉ mc.ffiEntryPcs
      · simp only [if_pos hprog]
        by_cases henc : encodedBytesInMemHOL mc.target.config
            (mc.target.getPc ms) (mc.target.getByte ms) mc.progAddresses
        · simp only [if_pos henc]
          split_ifs
          all_goals rfl
        · simp only [if_neg henc]
      · simp only [if_neg hprog]
        by_cases hhalt : mc.target.getPc ms = mc.haltPc
        · simp only [if_pos hhalt]
        · simp only [if_neg hhalt]
          by_cases hcc : mc.target.getPc ms = mc.ccachePc
          · simp only [if_pos hcc]
          · simp only [if_neg hcc]
            cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
            | none => simp_all
            | some index =>
              cases hname : holEl index mc.ffiNames with
              | sharedMem op =>
                cases hmm : sptAListLookup index mc.mmioInfo with
                | none => simp_all
                | some entry =>
                  rcases entry with ⟨nb, address, reg, returnPc⟩
                  cases address with
                  | addr r off =>
                    cases op with
                    | mappedRead =>
                      by_cases hguard :
                          (if nb = 0 then
                            (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                            else True) ∧
                          mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                            isValidMappedRead (mc.target.getPc ms) nb
                              (HolAddr.addr r off) reg returnPc mc.target ms
                              mc.progAddresses
                      · simp_all
                        cases hcall : callFFIHOL ffi (holEl index mc.ffiNames) [nb]
                            (HolByte.wordToBytes (mc.target.getReg ms r + off)
                              false) with
                        | final event => simp_all
                        | ret newFfi newBytes => simp_all
                      · simp only [if_neg hguard, hname, hmm]
                    | mappedWrite =>
                      by_cases hguard :
                          (if nb = 0 then
                            (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                            else True) ∧
                          mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                            isValidMappedWrite (mc.target.getPc ms) nb
                              (HolAddr.addr r off) reg returnPc mc.target ms
                              mc.progAddresses
                      · simp_all
                        cases hcall : callFFIHOL ffi (holEl index mc.ffiNames) [nb]
                            ((if nb = 0 then
                                HolByte.wordToBytes (mc.target.getReg ms reg) false
                              else HolByte.wordToBytesAux nb.toNat
                                (mc.target.getReg ms reg) false) ++
                              HolByte.wordToBytes (mc.target.getReg ms r + off)
                                false) with
                        | final event => simp_all
                        | ret newFfi newBytes => simp_all
                      · simp only [if_neg hguard, hname, hmm]
              | extCall name =>
                cases hmm : sptAListLookup index mc.mmioInfo with
                | some entry => simp_all
                | none =>
                  cases hread : readFfiBytearraysHOL mc ms with
                  | mk b1 b2 =>
                    cases b1 with
                    | none => simp_all
                    | some bytes =>
                      cases b2 with
                      | none => simp_all
                      | some bytes2 =>
                        simp_all
                        cases hcall : callFFIHOL ffi (holEl index mc.ffiNames)
                            bytes bytes2 with
                        | final event => simp_all
                        | ret newFfi newBytes => simp_all

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_step` (`target_itreeEquivScript.sml:134-145`).  The direct
    proof expands the FFI match cases and is longer than 2x the HOL proof. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_step" 134 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_step {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (n : Nat) :
    holEvaluate' mc ffi 0 ms = (.timeOut, mc, ms, ffi) ∧
    holEvaluate' mc ffi (n + 1) ms =
      match holEvaluate' mc ffi 1 ms with
      | (.timeOut, mc', ms', ffi') => holEvaluate' mc' ffi' n ms'
      | res => res := by
  constructor
  · rfl
  · simp only [holEvaluate']
    by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs
    · simp only [if_pos hprog]
      by_cases henc : encodedBytesInMemHOL mc.target.config
          (mc.target.getPc ms) (mc.target.getByte ms) mc.progAddresses
      · simp only [if_pos henc]
        by_cases hstate : [ms, mc.target.next ms,
            (applyOracleHOL mc.nextInterfer (mc.target.next ms)).1].all
              mc.target.stateOk = true ∧
            ∀ x, ¬ mc.progAddresses x →
              mc.target.getByte (mc.target.next ms) x = mc.target.getByte ms x
        · simp only [if_pos hstate]
        · simp only [if_neg hstate]
      · simp only [if_neg henc]
    · simp only [if_neg hprog]
      by_cases hhalt : mc.target.getPc ms = mc.haltPc
      · simp only [if_pos hhalt]
      · simp only [if_neg hhalt]
        by_cases hcc : mc.target.getPc ms = mc.ccachePc
        · simp only [if_pos hcc]
        · simp only [if_neg hcc]
          cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
          | none => simp_all
          | some ffiIndex =>
            cases hname : holEl ffiIndex mc.ffiNames with
            | sharedMem op =>
              cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
              | none => simp_all
              | some info =>
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                  cases op with
                  | mappedRead =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedRead (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hname, hlook]
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
                          (HolByte.wordToBytes (mc.target.getReg ms r + off)
                            false) with
                      | final event => simp_all
                      | ret newFfi newBytes => simp_all
                    · simp only [if_neg hguard, hname, hlook]
                  | mappedWrite =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedWrite (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hname, hlook]
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
                          ((if nb = 0 then
                              HolByte.wordToBytes (mc.target.getReg ms reg) false
                            else HolByte.wordToBytesAux nb.toNat
                              (mc.target.getReg ms reg) false) ++
                            HolByte.wordToBytes (mc.target.getReg ms r + off)
                              false) with
                      | final event => simp_all
                      | ret newFfi newBytes => simp_all
                    · simp only [if_neg hguard, hname, hlook]
            | extCall name =>
              cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
              | some entry => simp_all
              | none =>
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                  cases b1 with
                  | none => simp_all
                  | some bytes =>
                    cases b2 with
                    | none => simp_all
                    | some bytes2 =>
                      simp_all
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.extCall name) bytes bytes2 with
                      | final event => simp_all
                      | ret newFfi newBytes => simp_all

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_step_alt` (`target_itreeEquivScript.sml:147-159`).  The
    proof is about 2x the HOL proof because of the explicit four-tuple cases. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_step_alt" 147 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_step_alt {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (n : Nat) :
    holEvaluate' mc ffi 0 ms = (.timeOut, mc, ms, ffi) ∧
    holEvaluate' mc ffi (n + 1) ms =
      match holEvaluate' mc ffi n ms with
      | (.timeOut, mc', ms', ffi') => holEvaluate' mc' ffi' 1 ms'
      | res => res := by
  constructor
  · rfl
  · induction n generalizing mc ffi ms with
    | zero =>
      simp only [holEvaluate']
    | succ n ih =>
      rw [(holEvaluate'_step mc ffi ms (n + 1)).2]
      rcases h1 : holEvaluate' mc ffi 1 ms with ⟨r, mc1, ms1, ffi1⟩
      rw [(holEvaluate'_step mc ffi ms n).2]
      simp only [h1]
      cases r with
      | timeOut => exact ih mc1 ffi1 ms1
      | error => rfl
      | halt h => rfl

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_add` (`target_itreeEquivScript.sml:161-171`).  The proof is
    longer than 2x the HOL proof because of the explicit four-tuple cases. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_add" 161 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_add {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (a b : Nat) (mc : MachineConfig width state projection)
    (ffi : HolFfiState σ) (ms : state) :
    holEvaluate' mc ffi (a + b) ms =
      match holEvaluate' mc ffi b ms with
      | (.timeOut, mc', ms', ffi') => holEvaluate' mc' ffi' a ms'
      | res => res := by
  induction a generalizing mc ffi ms with
  | zero =>
    rw [Nat.zero_add]
    rcases hb : holEvaluate' mc ffi b ms with ⟨r, mc', ms', ffi'⟩
    cases r with
    | timeOut => rfl
    | error => rfl
    | halt h => rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    rw [(holEvaluate'_step_alt mc ffi ms (a + b)).2]
    rw [ih mc ffi ms]
    rcases hb : holEvaluate' mc ffi b ms with ⟨r, mc', ms', ffi'⟩
    cases r with
    | timeOut =>
      dsimp only
      rw [(holEvaluate'_step_alt mc' ffi' ms' a).2]
    | error => rfl
    | halt h => rfl

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_add_alt` (`target_itreeEquivScript.sml:173-181`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_add_alt" 173 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_add_alt {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (a b : Nat) (mc : MachineConfig width state projection)
    (ffi : HolFfiState σ) (ms : state) :
    holEvaluate' mc ffi (a + b) ms =
      match holEvaluate' mc ffi a ms with
      | (.timeOut, mc', ms', ffi') => holEvaluate' mc' ffi' b ms'
      | res => res := by
  rw [Nat.add_comm a b]
  exact holEvaluate'_add b a mc ffi ms

/-- Extracted one-step monotonicity reasoning from the HOL
    `evaluate'_io_events_mono` induction (`evaluate'_ind`).  The HOL proof
    inlines this case split in one tactic step; no standalone HOL declaration
    is claimed for this Flapjack-only helper. -/
private theorem holEvaluate'_one_ioEventsMono {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (res : MachineResult) (mc' : MachineConfig width state projection)
    (ms' : state) (ffi' : HolFfiState σ)
    (h : holEvaluate' mc ffi 1 ms = (res, mc', ms', ffi')) :
    ioEventsMonoHOL ffi ffi' := by
  simp only [holEvaluate'] at h
  by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
      mc.target.getPc ms ∉ mc.ffiEntryPcs
  · simp only [if_pos hprog] at h
    by_cases henc : encodedBytesInMemHOL mc.target.config
        (mc.target.getPc ms) (mc.target.getByte ms) mc.progAddresses
    · simp only [if_pos henc] at h
      by_cases hstate : [ms, mc.target.next ms,
          (applyOracleHOL mc.nextInterfer (mc.target.next ms)).1].all
            mc.target.stateOk = true ∧
          ∀ x, ¬ mc.progAddresses x →
            mc.target.getByte (mc.target.next ms) x = mc.target.getByte ms x
      · simp only [if_pos hstate] at h
        simp only [Prod.mk.injEq] at h
        rw [← h.2.2.2]
        exact ioEventsMonoHOL_refl ffi
      · simp only [if_neg hstate] at h
        simp only [Prod.mk.injEq] at h
        rw [← h.2.2.2]
        exact ioEventsMonoHOL_refl ffi
    · simp only [if_neg henc] at h
      simp only [Prod.mk.injEq] at h
      rw [← h.2.2.2]
      exact ioEventsMonoHOL_refl ffi
  · simp only [if_neg hprog] at h
    by_cases hhalt : mc.target.getPc ms = mc.haltPc
    · simp only [if_pos hhalt] at h
      simp only [Prod.mk.injEq] at h
      rw [← h.2.2.2]
      exact ioEventsMonoHOL_refl ffi
    · simp only [if_neg hhalt] at h
      by_cases hcc : mc.target.getPc ms = mc.ccachePc
      · simp only [if_pos hcc] at h
        simp only [Prod.mk.injEq] at h
        rw [← h.2.2.2]
        exact ioEventsMonoHOL_refl ffi
      · simp only [if_neg hcc] at h
        cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
        | none =>
          simp only [hfind] at h
          simp only [Prod.mk.injEq] at h
          rw [← h.2.2.2]
          exact ioEventsMonoHOL_refl ffi
        | some ffiIndex =>
          cases hname : holEl ffiIndex mc.ffiNames with
          | sharedMem op =>
            cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
            | none =>
              simp only [hfind, hname, hlook] at h
              simp only [Prod.mk.injEq] at h
              rw [← h.2.2.2]
              exact ioEventsMonoHOL_refl ffi
            | some info =>
              rcases info with ⟨nb, address, reg, pc'⟩
              cases address with
              | addr r off =>
                cases op with
                | mappedRead =>
                  by_cases hguard :
                      (if nb = 0 then
                        (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                        else True) ∧
                      mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                        isValidMappedRead (mc.target.getPc ms) nb
                          (HolAddr.addr r off) reg pc' mc.target ms
                          mc.progAddresses
                  · simp only [if_pos hguard, hfind, hname, hlook] at h
                    cases hcall : callFFIHOL ffi
                        (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
                        (HolByte.wordToBytes (mc.target.getReg ms r + off)
                          false) with
                    | final event =>
                      simp only [hcall] at h
                      simp only [Prod.mk.injEq] at h
                      rw [← h.2.2.2]
                      exact ioEventsMonoHOL_refl ffi
                    | ret newFfi newBytes =>
                      simp only [hcall] at h
                      simp only [Prod.mk.injEq] at h
                      rw [← h.2.2.2]
                      have hrel : callFFIRelHOL ffi newFfi :=
                        ⟨HolFfiName.sharedMem HolShmemOp.mappedRead, [nb],
                          HolByte.wordToBytes (mc.target.getReg ms r + off) false,
                          newBytes, hcall⟩
                      exact callFFIRelHOL_ioEventsMono hrel
                  · simp only [if_neg hguard, hfind, hname, hlook] at h
                    simp only [Prod.mk.injEq] at h
                    rw [← h.2.2.2]
                    exact ioEventsMonoHOL_refl ffi
                | mappedWrite =>
                  by_cases hguard :
                      (if nb = 0 then
                        (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                        else True) ∧
                      mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                        isValidMappedWrite (mc.target.getPc ms) nb
                          (HolAddr.addr r off) reg pc' mc.target ms
                          mc.progAddresses
                  · simp only [if_pos hguard, hfind, hname, hlook] at h
                    cases hcall : callFFIHOL ffi
                        (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
                        ((if nb = 0 then
                            HolByte.wordToBytes (mc.target.getReg ms reg) false
                          else HolByte.wordToBytesAux nb.toNat
                            (mc.target.getReg ms reg) false) ++
                          HolByte.wordToBytes (mc.target.getReg ms r + off)
                            false) with
                    | final event =>
                      simp only [hcall] at h
                      simp only [Prod.mk.injEq] at h
                      rw [← h.2.2.2]
                      exact ioEventsMonoHOL_refl ffi
                    | ret newFfi newBytes =>
                      simp only [hcall] at h
                      simp only [Prod.mk.injEq] at h
                      rw [← h.2.2.2]
                      have hrel : callFFIRelHOL ffi newFfi :=
                        ⟨HolFfiName.sharedMem HolShmemOp.mappedWrite, [nb],
                          (if nb = 0 then
                            HolByte.wordToBytes (mc.target.getReg ms reg) false
                          else HolByte.wordToBytesAux nb.toNat
                            (mc.target.getReg ms reg) false) ++
                          HolByte.wordToBytes (mc.target.getReg ms r + off) false,
                          newBytes, hcall⟩
                      exact callFFIRelHOL_ioEventsMono hrel
                  · simp only [if_neg hguard, hfind, hname, hlook] at h
                    simp only [Prod.mk.injEq] at h
                    rw [← h.2.2.2]
                    exact ioEventsMonoHOL_refl ffi
          | extCall name =>
            cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
            | some entry =>
              simp only [hfind, hname, hlook] at h
              simp only [Prod.mk.injEq] at h
              rw [← h.2.2.2]
              exact ioEventsMonoHOL_refl ffi
            | none =>
              cases hread : readFfiBytearraysHOL mc ms with
              | mk b1 b2 =>
                cases b1 with
                | none =>
                  simp only [hfind, hname, hlook, hread] at h
                  simp only [Prod.mk.injEq] at h
                  rw [← h.2.2.2]
                  exact ioEventsMonoHOL_refl ffi
                | some bytes =>
                  cases b2 with
                  | none =>
                    simp only [hfind, hname, hlook, hread] at h
                    simp only [Prod.mk.injEq] at h
                    rw [← h.2.2.2]
                    exact ioEventsMonoHOL_refl ffi
                  | some bytes2 =>
                    simp only [hfind, hname, hlook, hread] at h
                    cases hcall : callFFIHOL ffi
                        (HolFfiName.extCall name) bytes bytes2 with
                    | final event =>
                      simp only [hcall] at h
                      simp only [Prod.mk.injEq] at h
                      rw [← h.2.2.2]
                      exact ioEventsMonoHOL_refl ffi
                    | ret newFfi newBytes =>
                      simp only [hcall] at h
                      simp only [Prod.mk.injEq] at h
                      rw [← h.2.2.2]
                      have hrel : callFFIRelHOL ffi newFfi :=
                        ⟨HolFfiName.extCall name, bytes, bytes2, newBytes, hcall⟩
                      exact callFFIRelHOL_ioEventsMono hrel

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_io_events_mono`
    (`target_itreeEquivScript.sml:183-196`).  The one-step helper
    `holEvaluate'_one_ioEventsMono` mirrors HOL's inline `evaluate'_ind` FFI
    case split and is longer than 2x the HOL proof; the tagged theorem
    composes it with the clock induction. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_io_events_mono" 183 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_ioEventsMono {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (k : Nat) (ms : state) (res : MachineResult)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi' : HolFfiState σ)
    (h : holEvaluate' mc ffi k ms = (res, mc', ms', ffi')) :
    ioEventsMonoHOL ffi ffi' := by
  induction k generalizing mc ffi ms res mc' ms' ffi' with
  | zero =>
    simp only [holEvaluate', Prod.mk.injEq] at h
    rw [← h.2.2.2]
    exact ioEventsMonoHOL_refl ffi
  | succ k ih =>
    rw [(holEvaluate'_step mc ffi ms k).2] at h
    rcases h1 : holEvaluate' mc ffi 1 ms with ⟨r, mc1, ms1, ffi1⟩
    simp only [h1] at h
    cases r with
    | timeOut =>
      have hstep := holEvaluate'_one_ioEventsMono mc ffi ms
        MachineResult.timeOut mc1 ms1 ffi1 h1
      have hm := ih mc1 ffi1 ms1 res mc' ms' ffi' h
      exact ioEventsMonoHOL_trans ffi ffi1 ffi' ⟨hstep, hm⟩
    | error =>
      simp only [Prod.mk.injEq] at h
      rw [← h.2.2.2]
      exact holEvaluate'_one_ioEventsMono mc ffi ms
        MachineResult.error mc1 ms1 ffi1 h1
    | halt o =>
      simp only [Prod.mk.injEq] at h
      rw [← h.2.2.2]
      exact holEvaluate'_one_ioEventsMono mc ffi ms
        (MachineResult.halt o) mc1 ms1 ffi1 h1

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_add_clock` (`target_itreeEquivScript.sml:198-208`).  The
    proof is longer than 2x the HOL proof because it expands the step cases.
    The binder order keeps HOL's nested scope: premise `h`, then `k'`, then
    `hle`. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_add_clock" 198 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_addClock {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (k : Nat) (ms : state)
    (res : MachineResult × MachineConfig width state projection ×
      state × HolFfiState σ)
    (h : holEvaluate' mc ffi k ms = res ∧ res.1 ≠ .timeOut)
    (k' : Nat) (hle : k ≤ k') :
    holEvaluate' mc ffi k' ms = res := by
  induction k generalizing mc ffi ms res k' with
  | zero =>
    simp only [holEvaluate'] at h
    exact (h.2 (congrArg Prod.fst h.1.symm)).elim
  | succ k ih =>
    rw [(holEvaluate'_step mc ffi ms k).2] at h
    rcases h1 : holEvaluate' mc ffi 1 ms with ⟨r, mc1, ms1, ffi1⟩
    simp only [h1] at h
    cases r with
    | timeOut =>
      have hk' : k' = (k' - 1) + 1 := by omega
      rw [hk', (holEvaluate'_step mc ffi ms (k' - 1)).2]
      simp only [h1]
      exact ih mc1 ffi1 ms1 res h (k' - 1) (by omega)
    | error =>
      have hk' : k' = (k' - 1) + 1 := by omega
      rw [hk', (holEvaluate'_step mc ffi ms (k' - 1)).2]
      simp only [h1]
      exact h.1
    | halt o =>
      have hk' : k' = (k' - 1) + 1 := by omega
      rw [hk', (holEvaluate'_step mc ffi ms (k' - 1)).2]
      simp only [h1]
      exact h.1

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_agree` (`target_itreeEquivScript.sml:210-221`).  The proof
    is about 2x the HOL proof, using add-clock in both clock orders. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_agree" 210 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_agree {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (k1 : Nat) (ms : state)
    (res1 : MachineResult × MachineConfig width state projection ×
      state × HolFfiState σ)
    (k2 : Nat)
    (res2 : MachineResult × MachineConfig width state projection ×
      state × HolFfiState σ)
    (h : holEvaluate' mc ffi k1 ms = res1 ∧
      holEvaluate' mc ffi k2 ms = res2 ∧
      res1.1 ≠ .timeOut ∧ res2.1 ≠ .timeOut) :
    res1 = res2 := by
  rcases h with ⟨h1, h2, hnt1, hnt2⟩
  rcases le_total k1 k2 with hle | hle
  · have hadd := holEvaluate'_addClock mc ffi k1 ms res1 ⟨h1, hnt1⟩ k2 hle
    rw [← h2]
    exact hadd.symm
  · have hadd := holEvaluate'_addClock mc ffi k2 ms res2 ⟨h2, hnt2⟩ k1 hle
    rw [← h1]
    exact hadd

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_remove_clock` (`target_itreeEquivScript.sml:223-228`).  The
    proof is longer than 2x the HOL proof because it spells out the contradiction. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_remove_clock" 223 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_removeClock {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (k : Nat) (ms : state)
    (res : MachineResult × MachineConfig width state projection ×
      state × HolFfiState σ)
    (k' : Nat)
    (h : holEvaluate' mc ffi k ms = res ∧ res.1 = .timeOut ∧ k' ≤ k) :
    (holEvaluate' mc ffi k' ms).1 = .timeOut := by
  rcases h with ⟨hk, hto, hle⟩
  by_contra hne
  have hadd := holEvaluate'_addClock mc ffi k' ms
    (holEvaluate' mc ffi k' ms) ⟨rfl, hne⟩ k hle
  rw [hk] at hadd
  have hcontra : (holEvaluate' mc ffi k' ms).1 = .timeOut := by
    rw [← hadd]
    exact hto
  exact hne hcontra

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_min` (`target_itreeEquivScript.sml:230-253`).  The proof is
    longer than 2x the HOL proof because of the explicit four-tuple cases. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_min" 230 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_min {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state)
    (res : MachineResult × MachineConfig width state projection ×
      state × HolFfiState σ)
    (h : holEvaluate' mc ffi k ms = res ∧ res.1 ≠ .timeOut) :
    ∃ k' : Nat, k' ≤ k ∧ holEvaluate' mc ffi k' ms = res ∧
      ∀ m : Nat, m < k' →
        ∃ (mc' : MachineConfig width state projection) (ms' : state)
          (ffi' : HolFfiState σ),
          holEvaluate' mc ffi m ms = (.timeOut, mc', ms', ffi') := by
  induction k generalizing mc ffi ms res with
  | zero =>
    simp only [holEvaluate'] at h
    exact (h.2 (congrArg Prod.fst h.1.symm)).elim
  | succ k ih =>
    rw [(holEvaluate'_step_alt mc ffi ms k).2] at h
    rcases h0 : holEvaluate' mc ffi k ms with ⟨r, mc1, ms1, ffi1⟩
    simp only [h0] at h
    cases r with
    | timeOut =>
      refine ⟨k + 1, le_refl _, ?_, ?_⟩
      · rw [(holEvaluate'_step_alt mc ffi ms k).2]
        simp only [h0]
        exact h.1
      · intro m hm
        have hmk : m ≤ k := Nat.lt_succ_iff.mp hm
        have hto : (holEvaluate' mc ffi k ms).1 = .timeOut := by
          rw [h0]
        have hrem := holEvaluate'_removeClock mc ffi k ms
          (holEvaluate' mc ffi k ms) m ⟨rfl, hto, hmk⟩
        rcases hm : holEvaluate' mc ffi m ms with ⟨r', mc', ms', ffi'⟩
        simp only [hm] at hrem
        exact ⟨mc', ms', ffi', by rw [hrem]⟩
    | error =>
      rcases ih mc ffi ms (MachineResult.error, mc1, ms1, ffi1)
          ⟨h0, by
            intro hh
            cases hh⟩ with
        ⟨k', hk'le, hk'res, hk'min⟩
      refine ⟨k', le_trans hk'le (Nat.le_succ k), ?_, hk'min⟩
      exact hk'res.trans h.1
    | halt o =>
      rcases ih mc ffi ms (MachineResult.halt o, mc1, ms1, ffi1)
          ⟨h0, by
            intro hh
            cases hh⟩ with
        ⟨k', hk'le, hk'res, hk'min⟩
      refine ⟨k', le_trans hk'le (Nat.le_succ k), ?_, hk'min⟩
      exact hk'res.trans h.1

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_1_ffi_unchanged`
    (`target_itreeEquivScript.sml:255-265`).  The proof is longer than 2x the
    HOL proof because it case-splits the literal one-step FFI match. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_1_ffi_unchanged" 255 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_one_ffiUnchanged {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (res : MachineResult)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi' : HolFfiState σ)
    (h : holEvaluate' mc ffi 1 ms = (res, mc', ms', ffi') ∧ res ≠ .timeOut) :
    ffi = ffi' := by
  rcases h with ⟨h1, hnt⟩
  simp only [holEvaluate'] at h1
  split_ifs at h1
  all_goals try simp_all
  cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
  | none => simp_all
  | some ffiIndex =>
    cases hname : holEl ffiIndex mc.ffiNames with
    | sharedMem op =>
      cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
      | none => simp_all
      | some info =>
        rcases info with ⟨nb, address, reg, pc'⟩
        cases address with
        | addr r off =>
          cases op with
          | mappedRead =>
            simp only [hfind, hname, hlook] at h1
            split_ifs at h1
            all_goals try simp_all
            all_goals
              cases hcall : callFFIHOL ffi
                  (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
                  (HolByte.wordToBytes (mc.target.getReg ms r + off) false) with
              | final event => simp_all
              | ret newFfi newBytes => simp_all
          | mappedWrite =>
            simp only [hfind, hname, hlook] at h1
            split_ifs at h1
            all_goals try simp_all
            all_goals
              cases hcall : callFFIHOL ffi
                  (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
                  ((if nb = 0 then
                      HolByte.wordToBytes (mc.target.getReg ms reg) false
                    else HolByte.wordToBytesAux nb.toNat
                      (mc.target.getReg ms reg) false) ++
                    HolByte.wordToBytes (mc.target.getReg ms r + off) false) with
              | final event => simp_all
              | ret newFfi newBytes => simp_all
    | extCall name =>
      cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
      | some entry => simp_all
      | none =>
        cases hread : readFfiBytearraysHOL mc ms with
        | mk b1 b2 =>
          cases b1 with
          | none => simp_all
          | some bytes =>
            cases b2 with
            | none => simp_all
            | some bytes2 =>
              cases hcall : callFFIHOL ffi (HolFfiName.extCall name)
                  bytes bytes2 with
              | final event => simp_all
              | ret newFfi newBytes => simp_all

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_1_ffi_changed`
    (`target_itreeEquivScript.sml:267-365`).  The proof is longer than 2x the
    HOL proof because it expands the one-step FFI branch in both directions. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_1_ffi_changed" 267 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_one_ffiChanged {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (res : MachineResult)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi' : HolFfiState σ) :
    (holEvaluate' mc ffi 1 ms = (res, mc', ms', ffi') ∧ ffi' ≠ ffi) ↔
    res = .timeOut ∧
    ¬(mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs) ∧
    mc.target.getPc ms ≠ mc.haltPc ∧
    mc.target.getPc ms ≠ mc.ccachePc ∧
    mc' = { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer } ∧
    ∃ (n : Nat) (ws1 ws2 l : List (BitVec 8)),
      Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 = some n ∧
      ((holEl n mc.ffiNames = .sharedMem .mappedRead ∧
        ∃ (nb : BitVec 8) (ad : BitVec width) (r : Nat) (off : BitVec width)
          (reg : Nat) (pc' : BitVec width),
          sptAListLookup n mc.mmioInfo = some (nb, .addr r off, reg, pc') ∧
          ad = mc.target.getReg ms r + off ∧
          (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
          mc.sharedAddresses ad ∧
          isValidMappedRead (mc.target.getPc ms) nb (.addr r off) reg pc'
            mc.target ms mc.progAddresses ∧
          ws1 = [nb] ∧ ws2 = HolByte.wordToBytes ad false) ∨
       (holEl n mc.ffiNames = .sharedMem .mappedWrite ∧
        ∃ (nb : BitVec 8) (ad : BitVec width) (r : Nat) (off : BitVec width)
          (reg : Nat) (pc' : BitVec width),
          sptAListLookup n mc.mmioInfo = some (nb, .addr r off, reg, pc') ∧
          ad = mc.target.getReg ms r + off ∧
          (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
          mc.sharedAddresses ad ∧
          isValidMappedWrite (mc.target.getPc ms) nb (.addr r off) reg pc'
            mc.target ms mc.progAddresses ∧
          ws1 = [nb] ∧
          ws2 = (if nb = 0 then
              HolByte.wordToBytes (mc.target.getReg ms reg) false
            else HolByte.wordToBytesAux nb.toNat (mc.target.getReg ms reg) false) ++
            HolByte.wordToBytes ad false) ∨
       ((∃ s : MlString, holEl n mc.ffiNames = .extCall s ∧
          s ≠ MlString.implode []) ∧
        sptAListLookup n mc.mmioInfo = none ∧
        readFfiBytearraysHOL mc ms = (some ws1, some ws2))) ∧
      callFFIHOL ffi (holEl n mc.ffiNames) ws1 ws2 = .ret ffi' l ∧
      ms' = mc.ffiInterfer 0 (n, l, ms) := by
  constructor
  · rintro ⟨h1, hne⟩
    simp only [holEvaluate'] at h1
    by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs
    · simp only [if_pos hprog] at h1
      split_ifs at h1
      all_goals simp_all
    · simp only [if_neg hprog] at h1
      by_cases hhalt : mc.target.getPc ms = mc.haltPc
      · simp only [if_pos hhalt] at h1
        simp_all
      · simp only [if_neg hhalt] at h1
        by_cases hcc : mc.target.getPc ms = mc.ccachePc
        · simp only [if_pos hcc] at h1
          simp_all
        · simp only [if_neg hcc] at h1
          cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
          | none => simp_all
          | some n =>
            cases hname : holEl n mc.ffiNames with
            | sharedMem op =>
              cases hlook : sptAListLookup n mc.mmioInfo with
              | none => simp_all
              | some info =>
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                  cases op with
                  | mappedRead =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedRead (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hfind, hname, hlook] at h1
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
                          (HolByte.wordToBytes (mc.target.getReg ms r + off)
                            false) with
                      | final event => simp_all
                      | ret newFfi newBytes =>
                        simp only [hcall, applyOracleHOL] at h1
                        simp only [Prod.mk.injEq] at h1
                        rcases h1 with ⟨hr, hmc, hms, hffi⟩
                        refine ⟨hr.symm, hprog, hhalt, hcc, hmc.symm, ?_⟩
                        refine ⟨n, [nb],
                          HolByte.wordToBytes (mc.target.getReg ms r + off) false,
                          newBytes, ?_⟩
                        refine ⟨rfl, Or.inl ?_, ?_, hms.symm⟩
                        · refine ⟨hname, nb, mc.target.getReg ms r + off, r,
                            off, reg, pc', hlook, rfl, hguard.1, hguard.2.1,
                            hguard.2.2, rfl, rfl⟩
                        · simpa only [hname, ← hffi] using hcall
                    · simp only [if_neg hguard, hfind, hname, hlook] at h1
                      simp_all
                  | mappedWrite =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedWrite (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hfind, hname, hlook] at h1
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
                          ((if nb = 0 then
                              HolByte.wordToBytes (mc.target.getReg ms reg) false
                            else HolByte.wordToBytesAux nb.toNat
                              (mc.target.getReg ms reg) false) ++
                            HolByte.wordToBytes (mc.target.getReg ms r + off)
                              false) with
                      | final event => simp_all
                      | ret newFfi newBytes =>
                        simp only [hcall, applyOracleHOL] at h1
                        simp only [Prod.mk.injEq] at h1
                        rcases h1 with ⟨hr, hmc, hms, hffi⟩
                        refine ⟨hr.symm, hprog, hhalt, hcc, hmc.symm, ?_⟩
                        refine ⟨n, [nb],
                          (if nb = 0 then
                              HolByte.wordToBytes (mc.target.getReg ms reg) false
                            else HolByte.wordToBytesAux nb.toNat
                              (mc.target.getReg ms reg) false) ++
                            HolByte.wordToBytes (mc.target.getReg ms r + off)
                              false, newBytes, ?_⟩
                        refine ⟨rfl, Or.inr (Or.inl ?_), ?_, hms.symm⟩
                        · refine ⟨hname, nb, mc.target.getReg ms r + off, r,
                            off, reg, pc', hlook, rfl, hguard.1, hguard.2.1,
                            hguard.2.2, rfl, rfl⟩
                        · simpa only [hname, ← hffi] using hcall
                    · simp only [if_neg hguard, hfind, hname, hlook] at h1
                      simp_all
            | extCall name =>
              cases hlook : sptAListLookup n mc.mmioInfo with
              | some entry => simp_all
              | none =>
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                  cases b1 with
                  | none => simp_all
                  | some bytes =>
                    cases b2 with
                    | none => simp_all
                    | some bytes2 =>
                      simp only [hfind, hname, hlook, hread] at h1
                      cases hcall : callFFIHOL ffi (HolFfiName.extCall name)
                          bytes bytes2 with
                      | final event => simp_all
                      | ret newFfi newBytes =>
                        simp only [hcall, applyOracleHOL] at h1
                        simp only [Prod.mk.injEq] at h1
                        rcases h1 with ⟨hr, hmc, hms, hffi⟩
                        have hneName : name ≠ MlString.implode [] := by
                          intro hn
                          have hcall' : callFFIHOL ffi
                              (HolFfiName.extCall name) bytes bytes2 =
                              .ret newFfi newBytes := hcall
                          rw [hn] at hcall'
                          simp only [callFFIHOL] at hcall'
                          injection hcall' with hstate hbytes
                          exact hne (hstate.trans hffi).symm
                        refine ⟨hr.symm, hprog, hhalt, hcc, hmc.symm, ?_⟩
                        refine ⟨n, bytes, bytes2, newBytes, ?_⟩
                        refine ⟨rfl, Or.inr (Or.inr ?_), ?_, hms.symm⟩
                        · refine ⟨⟨name, ?_, hneName⟩, ?_, ?_⟩
                          · exact hname
                          · exact hlook
                          · rfl
                        · simpa only [hname, ← hffi] using hcall
  · intro hR
    rcases hR with ⟨hr, hprog, hhalt, hcc, hmc, hrest⟩
    rcases hrest with ⟨n, ws1, ws2, l, hfind, hdisj, hcall, hms⟩
    have hneName : holEl n mc.ffiNames ≠ .extCall (MlString.implode []) := by
      rcases hdisj with hdisj | hdisj | hdisj
      · rcases hdisj with ⟨hname, _⟩
        rw [hname]
        intro h
        cases h
      · rcases hdisj with ⟨hname, _⟩
        rw [hname]
        intro h
        cases h
      · rcases hdisj with ⟨⟨s, hsName, hsNe⟩, _⟩
        intro heq
        have hEq : s = MlString.implode [] := by
          have h := hsName.symm.trans heq
          injection h
        exact hsNe hEq
    have hneFfi : ffi' ≠ ffi := by
      intro hEq
      exact (callFFIHOL_ret_ioEvents_ne ffi ffi' (holEl n mc.ffiNames)
        ws1 ws2 l hcall hneName) (by rw [hEq])
    constructor
    · rw [hr, hmc, hms]
      rcases hdisj with hdisj | hdisj | hdisj
      · rcases hdisj with ⟨hname, nb, ad, r, off, reg, pc', hlook,
          had, hguard1, hshared, hvalid, hws1, hws2⟩
        rw [had] at hguard1 hshared hws2
        have hguard : (if nb = 0 then
            (mc.target.getReg ms r + off).toNat % (width / 8) = 0
            else True) ∧
          mc.sharedAddresses (mc.target.getReg ms r + off) ∧
            isValidMappedRead (mc.target.getPc ms) nb
              (HolAddr.addr r off) reg pc' mc.target ms mc.progAddresses :=
          ⟨hguard1, hshared, hvalid⟩
        have hcall' : callFFIHOL ffi
            (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
            (HolByte.wordToBytes (mc.target.getReg ms r + off) false) =
            .ret ffi' l := by
          simpa only [hname, hws1, hws2] using hcall
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hname, hlook, if_pos hguard, hcall', applyOracleHOL]
      · rcases hdisj with ⟨hname, nb, ad, r, off, reg, pc', hlook,
          had, hguard1, hshared, hvalid, hws1, hws2⟩
        rw [had] at hguard1 hshared hws2
        have hguard : (if nb = 0 then
            (mc.target.getReg ms r + off).toNat % (width / 8) = 0
            else True) ∧
          mc.sharedAddresses (mc.target.getReg ms r + off) ∧
            isValidMappedWrite (mc.target.getPc ms) nb
              (HolAddr.addr r off) reg pc' mc.target ms mc.progAddresses :=
          ⟨hguard1, hshared, hvalid⟩
        have hcall' : callFFIHOL ffi
            (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
            ((if nb = 0 then
                HolByte.wordToBytes (mc.target.getReg ms reg) false
              else HolByte.wordToBytesAux nb.toNat
                (mc.target.getReg ms reg) false) ++
              HolByte.wordToBytes (mc.target.getReg ms r + off) false) =
            .ret ffi' l := by
          simpa only [hname, hws1, hws2] using hcall
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hname, hlook, if_pos hguard, hcall', applyOracleHOL]
      · rcases hdisj with ⟨⟨s, hsName, hsNe⟩, hlook, hread⟩
        have hcall' : callFFIHOL ffi (HolFfiName.extCall s) ws1 ws2 =
            .ret ffi' l := by
          simpa only [hsName] using hcall
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hsName, hlook, hread, hcall', applyOracleHOL]
    · exact hneFfi

set_option maxHeartbeats 800000 in
/-- HOL `evaluate'_1_ffi_failed`
    (`target_itreeEquivScript.sml:319-366`).  HOL's existential `l` has a fresh
    type variable and is unused in the body; it is omitted as vacuous.  The
    proof is longer than 2x the HOL proof because it expands the one-step FFI
    branch in both directions. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_1_ffi_failed" 319 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_one_ffiFailed {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (outcome : HolFinalEvent)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi' : HolFfiState σ) :
    holEvaluate' mc ffi 1 ms =
      (.halt (.ffiOutcome outcome), mc', ms', ffi') ↔
    ¬(mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs) ∧
    mc.target.getPc ms ≠ mc.haltPc ∧
    mc.target.getPc ms ≠ mc.ccachePc ∧
    ms = ms' ∧ mc = mc' ∧ ffi = ffi' ∧
    ∃ (n : Nat) (ws1 ws2 : List (BitVec 8)),
      Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 = some n ∧
      ((holEl n mc.ffiNames = .sharedMem .mappedRead ∧
        ∃ (nb : BitVec 8) (ad : BitVec width) (r : Nat) (off : BitVec width)
          (reg : Nat) (pc' : BitVec width),
          sptAListLookup n mc.mmioInfo = some (nb, .addr r off, reg, pc') ∧
          ad = mc.target.getReg ms r + off ∧
          (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
          mc.sharedAddresses ad ∧
          isValidMappedRead (mc.target.getPc ms) nb (.addr r off) reg pc'
            mc.target ms mc.progAddresses ∧
          ws1 = [nb] ∧ ws2 = HolByte.wordToBytes ad false) ∨
       (holEl n mc.ffiNames = .sharedMem .mappedWrite ∧
        ∃ (nb : BitVec 8) (ad : BitVec width) (r : Nat) (off : BitVec width)
          (reg : Nat) (pc' : BitVec width),
          sptAListLookup n mc.mmioInfo = some (nb, .addr r off, reg, pc') ∧
          ad = mc.target.getReg ms r + off ∧
          (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
          mc.sharedAddresses ad ∧
          isValidMappedWrite (mc.target.getPc ms) nb (.addr r off) reg pc'
            mc.target ms mc.progAddresses ∧
          ws1 = [nb] ∧
          ws2 = (if nb = 0 then
              HolByte.wordToBytes (mc.target.getReg ms reg) false
            else HolByte.wordToBytesAux nb.toNat (mc.target.getReg ms reg) false) ++
            HolByte.wordToBytes ad false) ∨
       ((∃ s : MlString, holEl n mc.ffiNames = .extCall s ∧
          s ≠ MlString.implode []) ∧
        sptAListLookup n mc.mmioInfo = none ∧
        readFfiBytearraysHOL mc ms = (some ws1, some ws2))) ∧
      callFFIHOL ffi (holEl n mc.ffiNames) ws1 ws2 = .final outcome := by
  constructor
  · intro h1
    simp only [holEvaluate'] at h1
    by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs
    · simp only [if_pos hprog] at h1
      split_ifs at h1
      all_goals simp_all
    · simp only [if_neg hprog] at h1
      by_cases hhalt : mc.target.getPc ms = mc.haltPc
      · simp only [if_pos hhalt] at h1
        split_ifs at h1
        all_goals simp_all
      · simp only [if_neg hhalt] at h1
        by_cases hcc : mc.target.getPc ms = mc.ccachePc
        · simp only [if_pos hcc] at h1
          simp_all
        · simp only [if_neg hcc] at h1
          cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
          | none => simp_all
          | some n =>
            cases hname : holEl n mc.ffiNames with
            | sharedMem op =>
              cases hlook : sptAListLookup n mc.mmioInfo with
              | none => simp_all
              | some info =>
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                  cases op with
                  | mappedRead =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedRead (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hfind, hname, hlook] at h1
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
                          (HolByte.wordToBytes (mc.target.getReg ms r + off)
                            false) with
                      | final event =>
                        simp only [hcall] at h1
                        simp only [Prod.mk.injEq] at h1
                        rcases h1 with ⟨hres, hmc, hms, hffi⟩
                        injection hres with hout
                        injection hout with hEvent
                        refine ⟨hprog, hhalt, hcc, hms, hmc, hffi, ?_⟩
                        refine ⟨n, [nb],
                          HolByte.wordToBytes (mc.target.getReg ms r + off) false, ?_⟩
                        refine ⟨rfl, Or.inl ?_, ?_⟩
                        · refine ⟨hname, nb, mc.target.getReg ms r + off, r,
                            off, reg, pc', hlook, rfl, hguard.1, hguard.2.1,
                            hguard.2.2, rfl, rfl⟩
                        · simpa only [hname, hEvent] using hcall
                      | ret newFfi newBytes => simp_all
                    · simp only [if_neg hguard, hfind, hname, hlook] at h1
                      simp_all
                  | mappedWrite =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedWrite (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hfind, hname, hlook] at h1
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
                          ((if nb = 0 then
                              HolByte.wordToBytes (mc.target.getReg ms reg) false
                            else HolByte.wordToBytesAux nb.toNat
                              (mc.target.getReg ms reg) false) ++
                            HolByte.wordToBytes (mc.target.getReg ms r + off)
                              false) with
                      | final event =>
                        simp only [hcall] at h1
                        simp only [Prod.mk.injEq] at h1
                        rcases h1 with ⟨hres, hmc, hms, hffi⟩
                        injection hres with hout
                        injection hout with hEvent
                        refine ⟨hprog, hhalt, hcc, hms, hmc, hffi, ?_⟩
                        refine ⟨n, [nb],
                          (if nb = 0 then
                              HolByte.wordToBytes (mc.target.getReg ms reg) false
                            else HolByte.wordToBytesAux nb.toNat
                              (mc.target.getReg ms reg) false) ++
                            HolByte.wordToBytes (mc.target.getReg ms r + off)
                              false, ?_⟩
                        refine ⟨rfl, Or.inr (Or.inl ?_), ?_⟩
                        · refine ⟨hname, nb, mc.target.getReg ms r + off, r,
                            off, reg, pc', hlook, rfl, hguard.1, hguard.2.1,
                            hguard.2.2, rfl, rfl⟩
                        · simpa only [hname, hEvent] using hcall
                      | ret newFfi newBytes => simp_all
                    · simp only [if_neg hguard, hfind, hname, hlook] at h1
                      simp_all
            | extCall name =>
              cases hlook : sptAListLookup n mc.mmioInfo with
              | some entry => simp_all
              | none =>
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                  cases b1 with
                  | none => simp_all
                  | some bytes =>
                    cases b2 with
                    | none => simp_all
                    | some bytes2 =>
                      simp only [hfind, hname, hlook, hread] at h1
                      cases hcall : callFFIHOL ffi (HolFfiName.extCall name)
                          bytes bytes2 with
                      | final event =>
                        simp only [hcall] at h1
                        simp only [Prod.mk.injEq] at h1
                        rcases h1 with ⟨hres, hmc, hms, hffi⟩
                        injection hres with hout
                        injection hout with hEvent
                        have hneName : name ≠ MlString.implode [] := by
                          intro hn
                          have hcall' : callFFIHOL ffi
                              (HolFfiName.extCall name) bytes bytes2 =
                              .final event := hcall
                          rw [hn] at hcall'
                          simp only [callFFIHOL] at hcall'
                          cases hcall'
                        refine ⟨hprog, hhalt, hcc, hms, hmc, hffi, ?_⟩
                        refine ⟨n, bytes, bytes2, ?_⟩
                        refine ⟨rfl, Or.inr (Or.inr ?_), ?_⟩
                        · refine ⟨⟨name, ?_, hneName⟩, ?_, ?_⟩
                          · exact hname
                          · exact hlook
                          · rfl
                        · simpa only [hname, hEvent] using hcall
                      | ret newFfi newBytes => simp_all
  · intro hR
    rcases hR with ⟨hprog, hhalt, hcc, hms, hmc, hffi, rest⟩
    rcases rest with ⟨n, ws1, ws2, hfind, hdisj, hcall⟩
    rw [← hms, ← hmc, ← hffi]
    rcases hdisj with hdisj | hdisj | hdisj
    · rcases hdisj with ⟨hname, nb, ad, r, off, reg, pc', hlook,
        had, hguard1, hshared, hvalid, hws1, hws2⟩
      rw [had] at hguard1 hshared hws2
      have hguard : (if nb = 0 then
          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
          else True) ∧
        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
          isValidMappedRead (mc.target.getPc ms) nb
            (HolAddr.addr r off) reg pc' mc.target ms mc.progAddresses :=
        ⟨hguard1, hshared, hvalid⟩
      have hcall' : callFFIHOL ffi
          (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
          (HolByte.wordToBytes (mc.target.getReg ms r + off) false) =
          .final outcome := by
        simpa only [hname, hws1, hws2] using hcall
      simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
        hfind, hname, hlook, if_pos hguard, hcall']
    · rcases hdisj with ⟨hname, nb, ad, r, off, reg, pc', hlook,
        had, hguard1, hshared, hvalid, hws1, hws2⟩
      rw [had] at hguard1 hshared hws2
      have hguard : (if nb = 0 then
          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
          else True) ∧
        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
          isValidMappedWrite (mc.target.getPc ms) nb
            (HolAddr.addr r off) reg pc' mc.target ms mc.progAddresses :=
        ⟨hguard1, hshared, hvalid⟩
      have hcall' : callFFIHOL ffi
          (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
          ((if nb = 0 then
              HolByte.wordToBytes (mc.target.getReg ms reg) false
            else HolByte.wordToBytesAux nb.toNat
              (mc.target.getReg ms reg) false) ++
            HolByte.wordToBytes (mc.target.getReg ms r + off) false) =
          .final outcome := by
        simpa only [hname, hws1, hws2] using hcall
      simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
        hfind, hname, hlook, if_pos hguard, hcall']
    · rcases hdisj with ⟨⟨s, hsName, hsNe⟩, hlook, hread⟩
      have hcall' : callFFIHOL ffi (HolFfiName.extCall s) ws1 ws2 =
          .final outcome := by
        simpa only [hsName] using hcall
      simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
        hfind, hsName, hlook, hread, hcall']

/-- Flapjack-only mapping of one-step non-timeout itree results to the target
    machine result; `holEvalTo'_Ret_FinalFFI` makes the `finalFFI` case
    unreachable, so `.error` is only a total default there. -/
private def evalOneResult : TargetItreeResult → MachineResult
  | .termination => .halt .success
  | .outOfMemory => .halt .resourceLimitHit
  | .error => .error
  | .finalFFI _ _ => .error

/-- Flapjack-only one-step forward correspondence extracted from the HOL
    `eval_to'_ind`/`evaluate'_ind` branch proofs; no standalone HOL declaration
    is claimed for this helper. -/
private theorem holEvalTo'_one_ret_evaluate' {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (r : TargetItreeResult)
    (mc' : MachineConfig width state projection) (ms' : state)
    (h : holEvalTo' 1 mc ms = (.ret r, mc', ms')) :
    holEvaluate' mc ffi 1 ms = (evalOneResult r, mc', ms', ffi) := by
  cases r with
  | finalFFI p o =>
    exact (holEvalTo'_Ret_FinalFFI 1 mc ms p o mc' ms' h).elim
  | termination =>
    simp only [holEvalTo', holEvaluate', evalOneResult] at h ⊢
    by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs
    · simp only [if_pos hprog] at h ⊢
      split_ifs at h ⊢
      all_goals simp_all
    · simp only [if_neg hprog] at h ⊢
      by_cases hhalt : mc.target.getPc ms = mc.haltPc
      · simp only [if_pos hhalt] at h ⊢
        split_ifs at h ⊢
        all_goals simp_all
      · simp only [if_neg hhalt] at h ⊢
        by_cases hcc : mc.target.getPc ms = mc.ccachePc
        · simp only [if_pos hcc] at h ⊢
          simp_all
        · simp only [if_neg hcc] at h ⊢
          cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
          | none => simp_all
          | some index =>
            cases hname : holEl index mc.ffiNames with
            | sharedMem op =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | none => simp_all
              | some info =>
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                  cases op with
                  | mappedRead =>
                    simp only [hfind, hname, hlook] at h ⊢
                    split_ifs at h ⊢
                    all_goals simp_all
                  | mappedWrite =>
                    simp only [hfind, hname, hlook] at h ⊢
                    split_ifs at h ⊢
                    all_goals simp_all
            | extCall name =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | some entry => simp_all
              | none =>
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                  cases b1 with
                  | none => simp_all
                  | some bytes =>
                    cases b2 with
                    | none => simp_all
                    | some bytes2 =>
                      simp only [hfind, hname, hlook, hread] at h ⊢
                      split_ifs at h ⊢
                      all_goals simp_all
  | outOfMemory =>
    simp only [holEvalTo', holEvaluate', evalOneResult] at h ⊢
    by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs
    · simp only [if_pos hprog] at h ⊢
      split_ifs at h ⊢
      all_goals simp_all
    · simp only [if_neg hprog] at h ⊢
      by_cases hhalt : mc.target.getPc ms = mc.haltPc
      · simp only [if_pos hhalt] at h ⊢
        split_ifs at h ⊢
        all_goals simp_all
      · simp only [if_neg hhalt] at h ⊢
        by_cases hcc : mc.target.getPc ms = mc.ccachePc
        · simp only [if_pos hcc] at h ⊢
          simp_all
        · simp only [if_neg hcc] at h ⊢
          cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
          | none => simp_all
          | some index =>
            cases hname : holEl index mc.ffiNames with
            | sharedMem op =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | none => simp_all
              | some info =>
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                  cases op with
                  | mappedRead =>
                    simp only [hfind, hname, hlook] at h ⊢
                    split_ifs at h ⊢
                    all_goals simp_all
                  | mappedWrite =>
                    simp only [hfind, hname, hlook] at h ⊢
                    split_ifs at h ⊢
                    all_goals simp_all
            | extCall name =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | some entry => simp_all
              | none =>
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                  cases b1 with
                  | none => simp_all
                  | some bytes =>
                    cases b2 with
                    | none => simp_all
                    | some bytes2 =>
                      simp only [hfind, hname, hlook, hread] at h ⊢
                      split_ifs at h ⊢
                      all_goals simp_all
  | error =>
    simp only [holEvalTo', holEvaluate', evalOneResult] at h ⊢
    by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs
    · simp only [if_pos hprog] at h ⊢
      split_ifs at h ⊢
      all_goals try simp_all
      all_goals
        rcases h with ⟨hmc, hms⟩
        rw [← hms]
        exact hmc
    · simp only [if_neg hprog] at h ⊢
      by_cases hhalt : mc.target.getPc ms = mc.haltPc
      · simp only [if_pos hhalt] at h ⊢
        split_ifs at h ⊢
        all_goals simp_all
      · simp only [if_neg hhalt] at h ⊢
        by_cases hcc : mc.target.getPc ms = mc.ccachePc
        · simp only [if_pos hcc] at h ⊢
          simp_all
        · simp only [if_neg hcc] at h ⊢
          cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
          | none => simp_all
          | some index =>
            cases hname : holEl index mc.ffiNames with
            | sharedMem op =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | none => simp_all
              | some info =>
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                  cases op with
                  | mappedRead =>
                    simp only [hfind, hname, hlook] at h ⊢
                    split_ifs at h ⊢
                    all_goals simp_all
                  | mappedWrite =>
                    simp only [hfind, hname, hlook] at h ⊢
                    split_ifs at h ⊢
                    all_goals simp_all
            | extCall name =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | some entry => simp_all
              | none =>
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                  cases b1 with
                  | none => simp_all
                  | some bytes =>
                    cases b2 with
                    | none => simp_all
                    | some bytes2 =>
                      simp only [hfind, hname, hlook, hread] at h ⊢
                      split_ifs at h ⊢
                      all_goals simp_all

/-- Flapjack-only one-step forward divergence correspondence extracted from
    the HOL `eval_to'_ind`/`evaluate'_ind` branch proofs; no standalone HOL
    declaration is claimed for this helper. -/
private theorem holEvalTo'_one_div_evaluate' {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (mc' : MachineConfig width state projection) (ms' : state)
    (h : holEvalTo' 1 mc ms = (.div, mc', ms')) :
    holEvaluate' mc ffi 1 ms = (.timeOut, mc', ms', ffi) := by
  simp only [holEvalTo', holEvaluate'] at h ⊢
  by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
      mc.target.getPc ms ∉ mc.ffiEntryPcs
  · simp only [if_pos hprog] at h ⊢
    split_ifs at h ⊢
    all_goals simp_all
  · simp only [if_neg hprog] at h ⊢
    by_cases hhalt : mc.target.getPc ms = mc.haltPc
    · simp only [if_pos hhalt] at h ⊢
      split_ifs at h
      all_goals simp_all
    · simp only [if_neg hhalt] at h ⊢
      by_cases hcc : mc.target.getPc ms = mc.ccachePc
      · simp only [if_pos hcc] at h ⊢
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨_, hmc, hms⟩
        rw [hmc, hms]
      · simp only [if_neg hcc] at h ⊢
        cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
        | none => simp_all
        | some index =>
          cases hname : holEl index mc.ffiNames with
          | sharedMem op =>
            cases hlook : sptAListLookup index mc.mmioInfo with
            | none => simp_all
            | some info =>
              rcases info with ⟨nb, address, reg, pc'⟩
              cases address with
              | addr r off =>
                cases op with
                | mappedRead =>
                  simp only [hfind, hname, hlook] at h ⊢
                  split_ifs at h ⊢
                  all_goals simp_all
                | mappedWrite =>
                  simp only [hfind, hname, hlook] at h ⊢
                  split_ifs at h ⊢
                  all_goals simp_all
          | extCall name =>
            cases hlook : sptAListLookup index mc.mmioInfo with
            | some entry => simp_all
            | none =>
              cases hread : readFfiBytearraysHOL mc ms with
              | mk b1 b2 =>
                cases b1 with
                | none => simp_all
                | some bytes =>
                  cases b2 with
                  | none => simp_all
                  | some bytes2 =>
                    simp only [hfind, hname, hlook, hread] at h ⊢
                    split_ifs at h ⊢
                    all_goals try simp_all
                    all_goals
                      rcases h with ⟨hmc, hms⟩
                      rw [← hms, ← hmc]
                      rfl

/-- Flapjack-only one-step reverse correspondence for non-diverging results,
    extracted from the HOL `eval_to'_ind`/`evaluate'_ind` branch proofs; no
    standalone HOL declaration is claimed for this helper. -/
private theorem holEvaluate'_one_ret_evalTo' {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (r : TargetItreeResult)
    (mc' : MachineConfig width state projection) (ms' : state)
    (hnot : ∀ p o, r ≠ .finalFFI p o)
    (h : holEvaluate' mc ffi 1 ms = (evalOneResult r, mc', ms', ffi)) :
    holEvalTo' 1 mc ms = (.ret r, mc', ms') := by
  cases r with
  | finalFFI p o => exact (hnot p o rfl).elim
  | termination | outOfMemory =>
    simp only [holEvalTo', holEvaluate', evalOneResult] at h ⊢
    by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs
    · simp only [if_pos hprog] at h ⊢
      split_ifs at h ⊢
      all_goals simp_all
    · simp only [if_neg hprog] at h ⊢
      by_cases hhalt : mc.target.getPc ms = mc.haltPc
      · simp only [if_pos hhalt] at h ⊢
        split_ifs at h ⊢
        all_goals simp_all
      · simp only [if_neg hhalt] at h ⊢
        by_cases hcc : mc.target.getPc ms = mc.ccachePc
        · simp only [if_pos hcc] at h ⊢
          simp_all
        · simp only [if_neg hcc] at h ⊢
          cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
          | none => simp_all
          | some index =>
            cases hname : holEl index mc.ffiNames with
            | sharedMem op =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | none => simp_all
              | some info =>
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                  cases op with
                  | mappedRead =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedRead (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hfind, hname, hlook] at h ⊢
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
                          (HolByte.wordToBytes (mc.target.getReg ms r + off)
                            false) with
                      | final event => simp_all
                      | ret newFfi newBytes => simp_all
                    · simp only [if_neg hguard, hfind, hname, hlook] at h ⊢
                      simp_all
                  | mappedWrite =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedWrite (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hfind, hname, hlook] at h ⊢
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
                          ((if nb = 0 then
                              HolByte.wordToBytes (mc.target.getReg ms reg) false
                            else HolByte.wordToBytesAux nb.toNat
                              (mc.target.getReg ms reg) false) ++
                            HolByte.wordToBytes (mc.target.getReg ms r + off)
                              false) with
                      | final event => simp_all
                      | ret newFfi newBytes => simp_all
                    · simp only [if_neg hguard, hfind, hname, hlook] at h ⊢
                      simp_all
            | extCall name =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | some entry => simp_all
              | none =>
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                  cases b1 with
                  | none => simp_all
                  | some bytes =>
                    cases b2 with
                    | none => simp_all
                    | some bytes2 =>
                      simp only [hfind, hname, hlook, hread] at h ⊢
                      cases hcall : callFFIHOL ffi (HolFfiName.extCall name)
                          bytes bytes2 with
                      | final event => simp_all
                      | ret newFfi newBytes => simp_all
  | error =>
    simp only [holEvalTo', holEvaluate', evalOneResult] at h ⊢
    by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs
    · simp only [if_pos hprog] at h ⊢
      split_ifs at h ⊢
      all_goals try simp_all
      all_goals
        rcases h with ⟨hmc, hms⟩
        rw [← hms]
        exact hmc
    · simp only [if_neg hprog] at h ⊢
      by_cases hhalt : mc.target.getPc ms = mc.haltPc
      · simp only [if_pos hhalt] at h ⊢
        split_ifs at h ⊢
        all_goals simp_all
      · simp only [if_neg hhalt] at h ⊢
        by_cases hcc : mc.target.getPc ms = mc.ccachePc
        · simp only [if_pos hcc] at h ⊢
          simp_all
        · simp only [if_neg hcc] at h ⊢
          cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
          | none => simp_all
          | some index =>
            cases hname : holEl index mc.ffiNames with
            | sharedMem op =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | none => simp_all
              | some info =>
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                  cases op with
                  | mappedRead =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedRead (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hfind, hname, hlook] at h ⊢
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
                          (HolByte.wordToBytes (mc.target.getReg ms r + off)
                            false) with
                      | final event => simp_all
                      | ret newFfi newBytes => simp_all
                    · simp only [if_neg hguard, hfind, hname, hlook] at h ⊢
                      simp_all
                  | mappedWrite =>
                    by_cases hguard :
                        (if nb = 0 then
                          (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                          else True) ∧
                        mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                          isValidMappedWrite (mc.target.getPc ms) nb
                            (HolAddr.addr r off) reg pc' mc.target ms
                            mc.progAddresses
                    · simp only [if_pos hguard, hfind, hname, hlook] at h ⊢
                      cases hcall : callFFIHOL ffi
                          (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
                          ((if nb = 0 then
                              HolByte.wordToBytes (mc.target.getReg ms reg) false
                            else HolByte.wordToBytesAux nb.toNat
                              (mc.target.getReg ms reg) false) ++
                            HolByte.wordToBytes (mc.target.getReg ms r + off)
                              false) with
                      | final event => simp_all
                      | ret newFfi newBytes => simp_all
                    · simp only [if_neg hguard, hfind, hname, hlook] at h ⊢
                      simp_all
            | extCall name =>
              cases hlook : sptAListLookup index mc.mmioInfo with
              | some entry => simp_all
              | none =>
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                  cases b1 with
                  | none => simp_all
                  | some bytes =>
                    cases b2 with
                    | none => simp_all
                    | some bytes2 =>
                      simp only [hfind, hname, hlook, hread] at h ⊢
                      cases hcall : callFFIHOL ffi (HolFfiName.extCall name)
                          bytes bytes2 with
                      | final event => simp_all
                      | ret newFfi newBytes => simp_all

/-- Flapjack-only one-step reverse divergence correspondence extracted from
    the HOL `eval_to'_ind`/`evaluate'_ind` branch proofs; no standalone HOL
    declaration is claimed for this helper. -/
private theorem holEvaluate'_one_div_evalTo' {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (mc' : MachineConfig width state projection) (ms' : state)
    (h : holEvaluate' mc ffi 1 ms = (.timeOut, mc', ms', ffi)) :
    holEvalTo' 1 mc ms = (.div, mc', ms') := by
  simp only [holEvalTo', holEvaluate'] at h ⊢
  by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
      mc.target.getPc ms ∉ mc.ffiEntryPcs
  · simp only [if_pos hprog] at h ⊢
    split_ifs at h ⊢
    all_goals simp_all
  · simp only [if_neg hprog] at h ⊢
    by_cases hhalt : mc.target.getPc ms = mc.haltPc
    · simp only [if_pos hhalt] at h ⊢
      split_ifs at h ⊢
      all_goals simp_all
    · simp only [if_neg hhalt] at h ⊢
      by_cases hcc : mc.target.getPc ms = mc.ccachePc
      · simp only [if_pos hcc] at h ⊢
        simp_all
      · simp only [if_neg hcc] at h ⊢
        cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
        | none => simp_all
        | some index =>
          cases hname : holEl index mc.ffiNames with
          | sharedMem op =>
            cases hlook : sptAListLookup index mc.mmioInfo with
            | none => simp_all
            | some info =>
              rcases info with ⟨nb, address, reg, pc'⟩
              cases address with
              | addr r off =>
                cases op with
                | mappedRead =>
                  by_cases hguard :
                      (if nb = 0 then
                        (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                        else True) ∧
                      mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                        isValidMappedRead (mc.target.getPc ms) nb
                          (HolAddr.addr r off) reg pc' mc.target ms
                          mc.progAddresses
                  · simp only [if_pos hguard, hfind, hname, hlook] at h ⊢
                    cases hcall : callFFIHOL ffi
                        (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
                        (HolByte.wordToBytes (mc.target.getReg ms r + off)
                          false) with
                    | final event => simp_all
                    | ret newFfi newBytes =>
                      simp only [hcall] at h
                      simp only [Prod.mk.injEq] at h
                      rw [h.2.2.2] at hcall
                      have hunch := (callFFIHOL_return_unchanged ffi
                        (HolFfiName.sharedMem HolShmemOp.mappedRead) [nb]
                        (HolByte.wordToBytes (mc.target.getReg ms r + off)
                          false) newBytes).mp hcall
                      cases hunch.1
                  · simp only [if_neg hguard, hfind, hname, hlook] at h ⊢
                    simp_all
                | mappedWrite =>
                  by_cases hguard :
                      (if nb = 0 then
                        (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                        else True) ∧
                      mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                        isValidMappedWrite (mc.target.getPc ms) nb
                          (HolAddr.addr r off) reg pc' mc.target ms
                          mc.progAddresses
                  · simp only [if_pos hguard, hfind, hname, hlook] at h ⊢
                    cases hcall : callFFIHOL ffi
                        (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
                        ((if nb = 0 then
                            HolByte.wordToBytes (mc.target.getReg ms reg) false
                          else HolByte.wordToBytesAux nb.toNat
                            (mc.target.getReg ms reg) false) ++
                          HolByte.wordToBytes (mc.target.getReg ms r + off)
                            false) with
                    | final event => simp_all
                    | ret newFfi newBytes =>
                      simp only [hcall] at h
                      simp only [Prod.mk.injEq] at h
                      rw [h.2.2.2] at hcall
                      have hunch := (callFFIHOL_return_unchanged ffi
                        (HolFfiName.sharedMem HolShmemOp.mappedWrite) [nb]
                        ((if nb = 0 then
                            HolByte.wordToBytes (mc.target.getReg ms reg) false
                          else HolByte.wordToBytesAux nb.toNat
                            (mc.target.getReg ms reg) false) ++
                          HolByte.wordToBytes (mc.target.getReg ms r + off)
                            false) newBytes).mp hcall
                      cases hunch.1
                  · simp only [if_neg hguard, hfind, hname, hlook] at h ⊢
                    simp_all
          | extCall name =>
            cases hlook : sptAListLookup index mc.mmioInfo with
            | some entry => simp_all
            | none =>
              cases hread : readFfiBytearraysHOL mc ms with
              | mk b1 b2 =>
                cases b1 with
                | none => simp_all
                | some bytes =>
                  cases b2 with
                  | none => simp_all
                  | some bytes2 =>
                    simp only [hfind, hname, hlook, hread] at h ⊢
                    cases hcall : callFFIHOL ffi (HolFfiName.extCall name)
                        bytes bytes2 with
                    | final event => simp_all
                    | ret newFfi newBytes =>
                      simp only [hcall] at h
                      simp only [Prod.mk.injEq] at h
                      rw [h.2.2.2] at hcall
                      have hunch := (callFFIHOL_return_unchanged ffi
                        (HolFfiName.extCall name) bytes bytes2 newBytes).mp hcall
                      rcases hunch with ⟨hnameEq, hbytesEq⟩
                      rw [if_pos hnameEq]
                      rw [← hbytesEq]
                      simp only [applyOracleHOL] at h
                      rw [h.2.1, h.2.2.1]

private theorem haltRel_ne_finalFFI {r outcome}
    (hrel : holHaltRel r outcome) : ∀ p o, r ≠ .finalFFI p o := by
  intro p o hr
  subst hr
  simp [holHaltRel] at hrel

private theorem evalOneResult_of_haltRel {r outcome}
    (hrel : holHaltRel r outcome) : evalOneResult r = .halt outcome := by
  cases r
  all_goals cases outcome
  all_goals simp_all [holHaltRel, evalOneResult]

private theorem haltRel_ret_iff {r0 r outcome}
    (hrel : holHaltRel r outcome) :
    (r = r0) ↔ (evalOneResult r0 = .halt outcome) := by
  cases r
  all_goals cases outcome
  all_goals cases r0
  all_goals simp_all [holHaltRel, evalOneResult]

private theorem holEvalTo'_one_halt_iff {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (r : TargetItreeResult)
    (mc' : MachineConfig width state projection) (ms' : state)
    (outcome : HolOutcome) (hrel : holHaltRel r outcome) :
    holEvalTo' 1 mc ms = (.ret r, mc', ms') ↔
      holEvaluate' mc ffi 1 ms = (.halt outcome, mc', ms', ffi) := by
  constructor
  · intro hL
    have hR := holEvalTo'_one_ret_evaluate' mc ffi ms r mc' ms' hL
    rw [evalOneResult_of_haltRel hrel] at hR
    exact hR
  · intro hR
    have hR' : holEvaluate' mc ffi 1 ms =
        (evalOneResult r, mc', ms', ffi) := by
      rw [evalOneResult_of_haltRel hrel]
      exact hR
    exact holEvaluate'_one_ret_evalTo' mc ffi ms r mc' ms'
      (haltRel_ne_finalFFI hrel) hR'

private theorem holEvalTo'_one_error_iff {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (mc' : MachineConfig width state projection) (ms' : state) :
    holEvalTo' 1 mc ms = (.ret .error, mc', ms') ↔
      holEvaluate' mc ffi 1 ms = (.error, mc', ms', ffi) := by
  constructor
  · intro hL
    simpa only [evalOneResult] using
      holEvalTo'_one_ret_evaluate' mc ffi ms .error mc' ms' hL
  · intro hR
    have hR' : holEvaluate' mc ffi 1 ms =
        (evalOneResult .error, mc', ms', ffi) := by
      simpa only [evalOneResult] using hR
    exact holEvaluate'_one_ret_evalTo' mc ffi ms .error mc' ms'
      (by
        intro p o h
        cases h) hR'

private theorem holEvalTo'_one_div_iff {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (mc' : MachineConfig width state projection) (ms' : state) :
    holEvalTo' 1 mc ms = (.div, mc', ms') ↔
      holEvaluate' mc ffi 1 ms = (.timeOut, mc', ms', ffi) :=
  ⟨holEvalTo'_one_div_evaluate' mc ffi ms mc' ms',
    holEvaluate'_one_div_evalTo' mc ffi ms mc' ms'⟩

private theorem evalOneResult_eq_error_iff {r : TargetItreeResult}
    (hnot : ∀ p o, r ≠ .finalFFI p o) :
    evalOneResult r = .error ↔ r = .error := by
  cases r with
  | finalFFI p o => exact (hnot p o rfl).elim
  | termination => simp [evalOneResult]
  | outOfMemory => simp [evalOneResult]
  | error => simp [evalOneResult]

private theorem evalOneResult_ne_timeOut (r : TargetItreeResult) :
    evalOneResult r ≠ .timeOut := by
  cases r
  all_goals simp [evalOneResult]

set_option maxHeartbeats 1600000 in
/-- Flapjack-only simultaneous clock induction combining the three HOL
    `eval_to'_evaluate'_*` correspondences; extracted from the HOL
    `eval_to'_ind`/`evaluate'_ind` branch proofs and not a standalone HOL
    declaration. -/
private theorem holEvalTo'_evaluate'_all {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) :
    (∀ r mc' ms' outcome, holHaltRel r outcome →
      (holEvalTo' k mc ms = (.ret r, mc', ms') ↔
        holEvaluate' mc ffi k ms = (.halt outcome, mc', ms', ffi))) ∧
    (∀ mc' ms',
      (holEvalTo' k mc ms = (.ret .error, mc', ms') ↔
        holEvaluate' mc ffi k ms = (.error, mc', ms', ffi))) ∧
    (∀ mc' ms',
      (holEvalTo' k mc ms = (.div, mc', ms') ↔
        holEvaluate' mc ffi k ms = (.timeOut, mc', ms', ffi))) := by
  induction k generalizing mc ffi ms with
  | zero =>
    constructor
    · intro r mc' ms' outcome hrel
      simp only [holEvalTo', holEvaluate']
      constructor
      · intro h
        cases h
      · intro h
        cases h
    constructor
    · intro mc' ms'
      simp only [holEvalTo', holEvaluate']
      constructor
      · intro h
        cases h
      · intro h
        cases h
    · intro mc' ms'
      simp only [holEvalTo', holEvaluate', Prod.mk.injEq, and_true]
  | succ k ih =>
    have ih' := ih mc ffi ms
    have hEvalToStep := (holEvalTo'_step_alt mc ms k).2
    have hEvalStep := (holEvaluate'_step_alt mc ffi ms k).2
    rcases h0 : holEvalTo' k mc ms with ⟨tree, mc1, ms1⟩
    cases tree with
    | vis e f =>
      have hEvalToSucc : holEvalTo' (k + 1) mc ms =
          (.vis e f, mc1, ms1) := by
        rw [hEvalToStep, h0]
      rcases hE : holEvaluate' mc ffi k ms with ⟨resK, mcK, msK, ffiK⟩
      have hmono : ioEventsMonoHOL ffi ffiK :=
        holEvaluate'_ioEventsMono mc ffi k ms resK mcK msK ffiK hE
      have h0NotRet : ∀ r mc' ms', holEvalTo' k mc ms ≠
          (.ret r, mc', ms') := by
        intro r mc' ms' h
        rw [h0] at h
        cases h
      have h0NotDiv : ∀ mc' ms', holEvalTo' k mc ms ≠
          (.div, mc', ms') := by
        intro mc' ms' h
        rw [h0] at h
        cases h
      have hNoHalt : ∀ r mc' ms' outcome, holHaltRel r outcome →
          holEvaluate' mc ffi (k + 1) ms ≠
            (.halt outcome, mc', ms', ffi) := by
        intro r mc' ms' outcome hrel hR
        rw [hEvalStep, hE] at hR
        cases resK with
        | timeOut =>
          dsimp only at hR
          by_cases hffi : ffiK = ffi
          · rw [hffi] at hE
            exact h0NotDiv mcK msK ((ih'.2.2 mcK msK).mpr hE)
          · have hmono2 : ioEventsMonoHOL ffiK ffi :=
              holEvaluate'_ioEventsMono mcK ffiK 1 msK
                (.halt outcome) mc' ms' ffi hR
            have heq := ioEventsMonoHOL_antisym ffi ffiK ⟨hmono, hmono2⟩
            exact hffi heq.symm
        | error =>
          dsimp only at hR
          have hres : MachineResult.error = .halt outcome :=
            congrArg Prod.fst hR
          cases hres
        | halt o =>
          dsimp only at hR
          have hres : MachineResult.halt o = .halt outcome :=
            congrArg Prod.fst hR
          injection hres with houtEq
          have hffiEq : ffiK = ffi := by
            have := congrArg (fun p : MachineResult ×
              MachineConfig width state projection × state × HolFfiState σ =>
                p.2.2.2) hR
            exact this
          rw [houtEq, hffiEq] at hE
          exact h0NotRet r mcK msK ((ih'.1 r mcK msK outcome hrel).mpr hE)
      have hNoError : ∀ mc' ms', holEvaluate' mc ffi (k + 1) ms ≠
          (.error, mc', ms', ffi) := by
        intro mc' ms' hR
        rw [hEvalStep, hE] at hR
        cases resK with
        | timeOut =>
          dsimp only at hR
          by_cases hffi : ffiK = ffi
          · rw [hffi] at hE
            exact h0NotDiv mcK msK ((ih'.2.2 mcK msK).mpr hE)
          · have hmono2 : ioEventsMonoHOL ffiK ffi :=
              holEvaluate'_ioEventsMono mcK ffiK 1 msK
                .error mc' ms' ffi hR
            have heq := ioEventsMonoHOL_antisym ffi ffiK ⟨hmono, hmono2⟩
            exact hffi heq.symm
        | error =>
          dsimp only at hR
          have hffiEq : ffiK = ffi := by
            have := congrArg (fun p : MachineResult ×
              MachineConfig width state projection × state × HolFfiState σ =>
                p.2.2.2) hR
            exact this
          rw [hffiEq] at hE
          exact h0NotRet .error mcK msK ((ih'.2.1 mcK msK).mpr hE)
        | halt o =>
          dsimp only at hR
          have hres : MachineResult.halt o = .error :=
            congrArg Prod.fst hR
          cases hres
      have hNoTimeOut : ∀ mc' ms', holEvaluate' mc ffi (k + 1) ms ≠
          (.timeOut, mc', ms', ffi) := by
        intro mc' ms' hR
        rw [hEvalStep, hE] at hR
        cases resK with
        | timeOut =>
          dsimp only at hR
          by_cases hffi : ffiK = ffi
          · rw [hffi] at hE
            exact h0NotDiv mcK msK ((ih'.2.2 mcK msK).mpr hE)
          · have hmono2 : ioEventsMonoHOL ffiK ffi :=
              holEvaluate'_ioEventsMono mcK ffiK 1 msK
                .timeOut mc' ms' ffi hR
            have heq := ioEventsMonoHOL_antisym ffi ffiK ⟨hmono, hmono2⟩
            exact hffi heq.symm
        | error =>
          dsimp only at hR
          have hres : MachineResult.error = .timeOut :=
            congrArg Prod.fst hR
          cases hres
        | halt o =>
          dsimp only at hR
          have hres : MachineResult.halt o = .timeOut :=
            congrArg Prod.fst hR
          cases hres
      constructor
      · intro r mc' ms' outcome hrel
        constructor
        · intro hL
          rw [hEvalToSucc] at hL
          cases hL
        · intro hR
          exact absurd hR (hNoHalt r mc' ms' outcome hrel)
      constructor
      · intro mc' ms'
        constructor
        · intro hL
          rw [hEvalToSucc] at hL
          cases hL
        · intro hR
          exact absurd hR (hNoError mc' ms')
      · intro mc' ms'
        constructor
        · intro hL
          rw [hEvalToSucc] at hL
          cases hL
        · intro hR
          exact absurd hR (hNoTimeOut mc' ms')
    | div =>
      have hEvalK : holEvaluate' mc ffi k ms = (.timeOut, mc1, ms1, ffi) :=
        (ih'.2.2 mc1 ms1).mp h0
      constructor
      · intro r mc' ms' outcome hrel
        rw [hEvalToStep, h0, hEvalStep, hEvalK]
        simp only
        exact holEvalTo'_one_halt_iff mc1 ffi ms1 r mc' ms' outcome hrel
      constructor
      · intro mc' ms'
        rw [hEvalToStep, h0, hEvalStep, hEvalK]
        simp only
        exact holEvalTo'_one_error_iff mc1 ffi ms1 mc' ms'
      · intro mc' ms'
        rw [hEvalToStep, h0, hEvalStep, hEvalK]
        simp only
        exact holEvalTo'_one_div_iff mc1 ffi ms1 mc' ms'
    | ret r0 =>
      have hnotFinal : ∀ p o, r0 ≠ .finalFFI p o := by
        intro p o hr
        subst hr
        exact (holEvalTo'_Ret_FinalFFI k mc ms p o mc1 ms1) h0
      have hEvalK : holEvaluate' mc ffi k ms =
          (evalOneResult r0, mc1, ms1, ffi) := by
        cases r0 with
        | finalFFI p o => exact (hnotFinal p o rfl).elim
        | termination =>
          have h := (ih'.1 .termination mc1 ms1 .success
            (by simp [holHaltRel])).mp h0
          simpa only [evalOneResult] using h
        | outOfMemory =>
          have h := (ih'.1 .outOfMemory mc1 ms1 .resourceLimitHit
            (by simp [holHaltRel])).mp h0
          simpa only [evalOneResult] using h
        | error =>
          have h := (ih'.2.1 mc1 ms1).mp h0
          simpa only [evalOneResult] using h
      have hEvalToSucc : holEvalTo' (k + 1) mc ms =
          (.ret r0, mc1, ms1) := by
        rw [hEvalToStep, h0]
      have hEvalSucc : holEvaluate' mc ffi (k + 1) ms =
          (evalOneResult r0, mc1, ms1, ffi) := by
        rw [hEvalStep, hEvalK]
        cases r0
        all_goals simp [evalOneResult]
      constructor
      · intro r mc' ms' outcome hrel
        rw [hEvalToSucc, hEvalSucc]
        simp only [Prod.mk.injEq, HolDivItreeNext.ret.injEq, and_true]
        constructor
        · rintro ⟨hr0, hmc, hms⟩
          refine ⟨?_, hmc, hms⟩
          exact (haltRel_ret_iff hrel).mp hr0.symm
        · rintro ⟨heval, hmc, hms⟩
          refine ⟨?_, hmc, hms⟩
          exact ((haltRel_ret_iff hrel).mpr heval).symm
      constructor
      · intro mc' ms'
        rw [hEvalToSucc, hEvalSucc]
        simp only [Prod.mk.injEq, HolDivItreeNext.ret.injEq, and_true]
        rw [evalOneResult_eq_error_iff hnotFinal]
      · intro mc' ms'
        rw [hEvalToSucc, hEvalSucc]
        constructor
        · intro h
          have : HolDivItreeNext.ret r0 = HolDivItreeNext.div :=
            congrArg Prod.fst h
          cases this
        · intro h
          have heval : evalOneResult r0 = .timeOut :=
            congrArg Prod.fst h
          exact absurd heval (evalOneResult_ne_timeOut r0)

set_option maxHeartbeats 1600000 in
/-- HOL `eval_to'_evaluate'_halt_rel`
    (`target_itreeEquivScript.sml:391-428`).  The simultaneous clock induction
    and one-step helpers are longer than 2x the HOL proof (disclosed beside the
    private helpers and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "eval_to'_evaluate'_halt_rel" 391 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_evaluate'_haltRel {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (r : TargetItreeResult) (outcome : HolOutcome) (k : Nat)
    (mc : MachineConfig width state projection) (ms : state)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi : HolFfiState σ) (hrel : holHaltRel r outcome) :
    (holEvalTo' k mc ms = (.ret r, mc', ms') ↔
      holEvaluate' mc ffi k ms = (.halt outcome, mc', ms', ffi)) :=
  (holEvalTo'_evaluate'_all k mc ffi ms).1 r mc' ms' outcome hrel

set_option maxHeartbeats 1600000 in
/-- HOL `eval_to'_evaluate'_error`
    (`target_itreeEquivScript.sml:430-462`).  The simultaneous clock induction
    and one-step helpers are longer than 2x the HOL proof (disclosed beside the
    private helpers and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "eval_to'_evaluate'_error" 430 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_evaluate'_error {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ms : state)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi : HolFfiState σ) :
    (holEvalTo' k mc ms = (.ret .error, mc', ms') ↔
      holEvaluate' mc ffi k ms = (.error, mc', ms', ffi)) :=
  (holEvalTo'_evaluate'_all k mc ffi ms).2.1 mc' ms'

set_option maxHeartbeats 1600000 in
/-- HOL `eval_to'_evaluate'_timeout`
    (`target_itreeEquivScript.sml:464-499`).  The simultaneous clock induction
    and one-step helpers are longer than 2x the HOL proof (disclosed beside the
    private helpers and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "eval_to'_evaluate'_timeout" 464 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_evaluate'_timeout {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ms : state)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi : HolFfiState σ) :
    (holEvalTo' k mc ms = (.div, mc', ms') ↔
      holEvaluate' mc ffi k ms = (.timeOut, mc', ms', ffi)) :=
  (holEvalTo'_evaluate'_all k mc ffi ms).2.2 mc' ms'

set_option maxHeartbeats 1600000 in
/-- HOL `eval_evaluate_halt_rel`
    (`target_itreeEquivScript.sml:501-526`).  The proof uses the simultaneous
    clock induction and one-step helpers above and is longer than 2x the HOL
    proof (disclosed beside the private helpers and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "eval_evaluate_halt_rel" 501 (words_as_type_indexed_bitvec)]
theorem holEval_evaluate_haltRel {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (r : TargetItreeResult) (outcome : HolOutcome)
    (mc : MachineConfig width state projection) (ms : state)
    (ffi : HolFfiState σ) (hrel : holHaltRel r outcome) :
    (holEval (mc, ms) = .ret r ↔
      ∃ k ms', evaluateTargetHOL mc ffi k ms = (.halt outcome, ms', ffi)) := by
  rw [holEval_alt_def]
  let P : Nat → Prop := fun k => ∀ mc' ms',
    holEvalTo' k mc ms ≠ (.div, mc', ms')
  by_cases hnone : holOptionSome P = none
  · rw [hnone]
    constructor
    · intro h
      cases h
    · intro ⟨k, ms', hEval⟩
      rw [holEvaluate_evaluate'] at hEval
      rcases hq : holEvaluate' mc ffi k ms with ⟨res, mcK, msK, ffiK⟩
      rw [hq] at hEval
      have hres : res = .halt outcome := congrArg Prod.fst hEval
      have hms : msK = ms' := by
        have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.1) hEval
        exact this
      have hffi : ffiK = ffi := by
        have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.2) hEval
        exact this
      have hEvalQuad : holEvaluate' mc ffi k ms =
          (.halt outcome, mcK, ms', ffi) := by
        rw [hq, hres, hms, hffi]
      have hRet : holEvalTo' k mc ms = (.ret r, mcK, ms') :=
        (holEvalTo'_evaluate'_haltRel r outcome k mc ms mcK ms' ffi hrel).mpr hEvalQuad
      have hPk : P k := by
        intro mc' ms' hd
        rw [hRet] at hd
        cases hd
      exact absurd hPk (holOptionSome_none hnone k)
  · cases hsome : holOptionSome P with
    | none => exact absurd hsome hnone
    | some j =>
      dsimp only
      have hPj : P j := holOptionSome_some hsome
      constructor
      · intro hL
        rcases hresJ : holEvalTo' j mc ms with ⟨tree, mcJ, msJ⟩
        rw [hresJ] at hL
        simp only at hL
        have hresJ' : holEvalTo' j mc ms = (.ret r, mcJ, msJ) := by
          rw [hresJ]
          exact congrArg (fun t => (t, mcJ, msJ)) hL
        have hR := (holEvalTo'_evaluate'_haltRel r outcome j mc ms mcJ msJ ffi hrel).mp hresJ'
        refine ⟨j, msJ, ?_⟩
        rw [holEvaluate_evaluate', hR]
      · intro ⟨k, ms', hEval⟩
        rw [holEvaluate_evaluate'] at hEval
        rcases hq : holEvaluate' mc ffi k ms with ⟨res, mcK, msK, ffiK⟩
        rw [hq] at hEval
        have hres : res = .halt outcome := congrArg Prod.fst hEval
        have hms : msK = ms' := by
          have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.1) hEval
          exact this
        have hffi : ffiK = ffi := by
          have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.2) hEval
          exact this
        have hEvalQuad : holEvaluate' mc ffi k ms =
            (.halt outcome, mcK, ms', ffi) := by
          rw [hq, hres, hms, hffi]
        have hRetK : holEvalTo' k mc ms = (.ret r, mcK, ms') :=
          (holEvalTo'_evaluate'_haltRel r outcome k mc ms mcK ms' ffi hrel).mpr hEvalQuad
        have hndivJ : (holEvalTo' j mc ms).1 ≠ .div := by
          rintro hdiv
          rcases hresJ2 : holEvalTo' j mc ms with ⟨tree, mcJ, msJ⟩
          rw [hresJ2] at hdiv
          simp only at hdiv
          exact hPj mcJ msJ (by rw [hresJ2, hdiv])
        have hEq := holEvalTo'_agree j mc ms (holEvalTo' j mc ms)
          (holEvalTo' k mc ms) k ⟨rfl, rfl, hndivJ, by
            rw [hRetK]
            intro h
            cases h⟩
        rw [hEq, hRetK]

set_option maxHeartbeats 1600000 in
/-- HOL `eval_evaluate_error`
    (`target_itreeEquivScript.sml:528-552`).  The proof uses the simultaneous
    clock induction and one-step helpers above and is longer than 2x the HOL
    proof (disclosed beside the private helpers and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "eval_evaluate_error" 528 (words_as_type_indexed_bitvec)]
theorem holEval_evaluate_error {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (ffi : HolFfiState σ) :
    (holEval (mc, ms) = .ret .error ↔
      ∃ k ms', evaluateTargetHOL mc ffi k ms = (.error, ms', ffi)) := by
  rw [holEval_alt_def]
  let P : Nat → Prop := fun k => ∀ mc' ms',
    holEvalTo' k mc ms ≠ (.div, mc', ms')
  by_cases hnone : holOptionSome P = none
  · rw [hnone]
    constructor
    · intro h
      cases h
    · intro ⟨k, ms', hEval⟩
      rw [holEvaluate_evaluate'] at hEval
      rcases hq : holEvaluate' mc ffi k ms with ⟨res, mcK, msK, ffiK⟩
      rw [hq] at hEval
      have hres : res = .error := congrArg Prod.fst hEval
      have hms : msK = ms' := by
        have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.1) hEval
        exact this
      have hffi : ffiK = ffi := by
        have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.2) hEval
        exact this
      have hEvalQuad : holEvaluate' mc ffi k ms =
          (.error, mcK, ms', ffi) := by
        rw [hq, hres, hms, hffi]
      have hRet : holEvalTo' k mc ms = (.ret .error, mcK, ms') :=
        (holEvalTo'_evaluate'_error k mc ms mcK ms' ffi).mpr hEvalQuad
      have hPk : P k := by
        intro mc' ms' hd
        rw [hRet] at hd
        cases hd
      exact absurd hPk (holOptionSome_none hnone k)
  · cases hsome : holOptionSome P with
    | none => exact absurd hsome hnone
    | some j =>
      dsimp only
      have hPj : P j := holOptionSome_some hsome
      constructor
      · intro hL
        rcases hresJ : holEvalTo' j mc ms with ⟨tree, mcJ, msJ⟩
        rw [hresJ] at hL
        simp only at hL
        have hresJ' : holEvalTo' j mc ms = (.ret .error, mcJ, msJ) := by
          rw [hresJ]
          exact congrArg (fun t => (t, mcJ, msJ)) hL
        have hR := (holEvalTo'_evaluate'_error j mc ms mcJ msJ ffi).mp hresJ'
        refine ⟨j, msJ, ?_⟩
        rw [holEvaluate_evaluate', hR]
      · intro ⟨k, ms', hEval⟩
        rw [holEvaluate_evaluate'] at hEval
        rcases hq : holEvaluate' mc ffi k ms with ⟨res, mcK, msK, ffiK⟩
        rw [hq] at hEval
        have hres : res = .error := congrArg Prod.fst hEval
        have hms : msK = ms' := by
          have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.1) hEval
          exact this
        have hffi : ffiK = ffi := by
          have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.2) hEval
          exact this
        have hEvalQuad : holEvaluate' mc ffi k ms =
            (.error, mcK, ms', ffi) := by
          rw [hq, hres, hms, hffi]
        have hRetK : holEvalTo' k mc ms = (.ret .error, mcK, ms') :=
          (holEvalTo'_evaluate'_error k mc ms mcK ms' ffi).mpr hEvalQuad
        have hndivJ : (holEvalTo' j mc ms).1 ≠ .div := by
          rintro hdiv
          rcases hresJ2 : holEvalTo' j mc ms with ⟨tree, mcJ, msJ⟩
          rw [hresJ2] at hdiv
          simp only at hdiv
          exact hPj mcJ msJ (by rw [hresJ2, hdiv])
        have hEq := holEvalTo'_agree j mc ms (holEvalTo' j mc ms)
          (holEvalTo' k mc ms) k ⟨rfl, rfl, hndivJ, by
            rw [hRetK]
            intro h
            cases h⟩
        rw [hEq, hRetK]

set_option maxHeartbeats 1600000 in
/-- HOL `eval_evaluate_timeout`
    (`target_itreeEquivScript.sml:554-574`).  The proof uses the simultaneous
    clock induction and one-step helpers above and is longer than 2x the HOL
    proof (disclosed beside the private helpers and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "eval_evaluate_timeout" 554 (words_as_type_indexed_bitvec)]
theorem holEval_evaluate_timeout {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (ffi : HolFfiState σ) :
    (holEval (mc, ms) = .div ↔
      ∀ k, ∃ ms', evaluateTargetHOL mc ffi k ms = (.timeOut, ms', ffi)) := by
  rw [holEval_alt_def]
  let P : Nat → Prop := fun k => ∀ mc' ms',
    holEvalTo' k mc ms ≠ (.div, mc', ms')
  by_cases hnone : holOptionSome P = none
  · rw [hnone]
    constructor
    · intro _ k
      have hnk : ¬ P k := holOptionSome_none hnone k
      unfold P at hnk
      push Not at hnk
      rcases hnk with ⟨mc', ms', hdiv⟩
      have hEvalQuad := (holEvalTo'_evaluate'_timeout k mc ms mc' ms' ffi).mp hdiv
      refine ⟨ms', ?_⟩
      rw [holEvaluate_evaluate', hEvalQuad]
    · intro _
      rfl
  · cases hsome : holOptionSome P with
    | none => exact absurd hsome hnone
    | some j =>
      dsimp only
      have hPj : P j := holOptionSome_some hsome
      constructor
      · intro hL
        rcases hresJ : holEvalTo' j mc ms with ⟨tree, mcJ, msJ⟩
        rw [hresJ] at hL
        simp only at hL
        exact absurd (by rw [hresJ, hL] : holEvalTo' j mc ms = (.div, mcJ, msJ))
          (hPj mcJ msJ)
      · intro hAll
        rcases hAll j with ⟨ms', hEval⟩
        rw [holEvaluate_evaluate'] at hEval
        rcases hq : holEvaluate' mc ffi j ms with ⟨res, mcK, msK, ffiK⟩
        rw [hq] at hEval
        have hres : res = .timeOut := congrArg Prod.fst hEval
        have hms : msK = ms' := by
          have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.1) hEval
          exact this
        have hffi : ffiK = ffi := by
          have := congrArg (fun p : MachineResult × state × HolFfiState σ => p.2.2) hEval
          exact this
        have hEvalQuad : holEvaluate' mc ffi j ms =
            (.timeOut, mcK, ms', ffi) := by
          rw [hq, hres, hms, hffi]
        have hDiv : holEvalTo' j mc ms = (.div, mcK, ms') :=
          (holEvalTo'_evaluate'_timeout j mc ms mcK ms' ffi).mpr hEvalQuad
        exact absurd hDiv (hPj mcK ms')

set_option maxHeartbeats 1600000 in
/-- HOL `evaluate'_1_ffi_changed_eval_to'`
    (`target_itreeEquivScript.sml:576-581`).  The proof unfolds the changed-FFI
    disjunction into a `Vis'` node and is longer than 2x the HOL proof (disclosed
    in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_1_ffi_changed_eval_to'" 576 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_one_ffiChanged_evalTo' {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (res : MachineResult)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi' : HolFfiState σ)
    (h : holEvaluate' mc ffi 1 ms = (res, mc', ms', ffi') ∧ ffi' ≠ ffi) :
    ∃ (s : HolFfiName) (conf ws : List (BitVec 8))
      (f : List (BitVec 8) → MachineConfig width state projection × state)
      (ms'' : state),
      holEvalTo' 1 mc ms = (.vis (s, conf, ws) f, mc', ms'') := by
  have hR := (holEvaluate'_one_ffiChanged mc ffi ms res mc' ms' ffi').mp h
  rcases hR with ⟨hr, hprog, hhalt, hcc, hmc, n, ws1, ws2, l,
    hfind, hdisj, hcall, hms⟩
  rcases hdisj with hdisj | hdisj | hdisj
  · rcases hdisj with ⟨hname, nb, ad, r, off, reg, pc', hlook, had,
      hguard, hshared, hvalid, hws1, hws2⟩
    refine ⟨.sharedMem .mappedRead, ws1, ws2,
      fun newBytes => (mc', mc.ffiInterfer 0 (n, newBytes, ms)), ms, ?_⟩
    refine (holEvalTo'_one_vis mc ms (.sharedMem .mappedRead) ws1 ws2
      (fun newBytes => (mc', mc.ffiInterfer 0 (n, newBytes, ms))) mc' ms).mpr ?_
    refine ⟨hprog, hhalt, hcc, n, hfind, Or.inl ?_, ?_, ?_, hmc, rfl, rfl⟩
    · refine ⟨rfl, nb, ad, r, off, reg, pc', hlook, had, hguard,
        hshared, hvalid, hws1, hws2⟩
    · intro h
      cases h
    · exact hname.symm
  · rcases hdisj with ⟨hname, nb, ad, r, off, reg, pc', hlook, had,
      hguard, hshared, hvalid, hws1, hws2⟩
    refine ⟨.sharedMem .mappedWrite, ws1, ws2,
      fun newBytes => (mc', mc.ffiInterfer 0 (n, newBytes, ms)), ms, ?_⟩
    refine (holEvalTo'_one_vis mc ms (.sharedMem .mappedWrite) ws1 ws2
      (fun newBytes => (mc', mc.ffiInterfer 0 (n, newBytes, ms))) mc' ms).mpr ?_
    refine ⟨hprog, hhalt, hcc, n, hfind, Or.inr (Or.inl ?_), ?_, ?_, hmc, rfl, rfl⟩
    · refine ⟨rfl, nb, ad, r, off, reg, pc', hlook, had, hguard,
        hshared, hvalid, hws1, hws2⟩
    · intro h
      cases h
    · exact hname.symm
  · rcases hdisj with ⟨⟨t, hname, htne⟩, hlook, hread⟩
    refine ⟨.extCall t, ws1, ws2,
      fun newBytes => (mc', mc.ffiInterfer 0 (n, newBytes, ms)), ms, ?_⟩
    refine (holEvalTo'_one_vis mc ms (.extCall t) ws1 ws2
      (fun newBytes => (mc', mc.ffiInterfer 0 (n, newBytes, ms))) mc' ms).mpr ?_
    refine ⟨hprog, hhalt, hcc, n, hfind, Or.inr (Or.inr ?_), ?_, ?_, hmc, rfl, rfl⟩
    · exact ⟨t, rfl, hlook, hread⟩
    · intro h
      injection h with ht
      exact htne ht
    · exact hname.symm

set_option maxHeartbeats 1600000 in
/-- HOL `evaluate'_1_ffi_failed_eval_to'`
    (`target_itreeEquivScript.sml:583-588`).  The proof unfolds the failed-FFI
    disjunction into a `Vis'` node and is longer than 2x the HOL proof (disclosed
    in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_1_ffi_failed_eval_to'" 583 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_one_ffiFailed_evalTo' {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (outcome : HolFinalEvent)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi' : HolFfiState σ)
    (h : holEvaluate' mc ffi 1 ms =
      (.halt (.ffiOutcome outcome), mc', ms', ffi')) :
    ∃ (s : HolFfiName) (conf ws : List (BitVec 8))
      (f : List (BitVec 8) → MachineConfig width state projection × state)
      (mc'' : MachineConfig width state projection),
      holEvalTo' 1 mc ms = (.vis (s, conf, ws) f, mc'', ms') := by
  have hR := (holEvaluate'_one_ffiFailed mc ffi ms outcome mc' ms' ffi').mp h
  rcases hR with ⟨hprog, hhalt, hcc, hms, hmc, hffi, n, ws1, ws2,
    hfind, hdisj, hcall⟩
  let mc1 := { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
  rcases hdisj with hdisj | hdisj | hdisj
  · rcases hdisj with ⟨hname, nb, ad, r, off, reg, pc', hlook, had,
      hguard, hshared, hvalid, hws1, hws2⟩
    refine ⟨.sharedMem .mappedRead, ws1, ws2,
      fun newBytes => (mc1, mc.ffiInterfer 0 (n, newBytes, ms)), mc1, ?_⟩
    refine (holEvalTo'_one_vis mc ms (.sharedMem .mappedRead) ws1 ws2
      (fun newBytes => (mc1, mc.ffiInterfer 0 (n, newBytes, ms))) mc1 ms').mpr ?_
    refine ⟨hprog, hhalt, hcc, n, hfind, Or.inl ?_, ?_, ?_, rfl, hms.symm, rfl⟩
    · refine ⟨rfl, nb, ad, r, off, reg, pc', hlook, had, hguard,
        hshared, hvalid, hws1, hws2⟩
    · intro h
      cases h
    · exact hname.symm
  · rcases hdisj with ⟨hname, nb, ad, r, off, reg, pc', hlook, had,
      hguard, hshared, hvalid, hws1, hws2⟩
    refine ⟨.sharedMem .mappedWrite, ws1, ws2,
      fun newBytes => (mc1, mc.ffiInterfer 0 (n, newBytes, ms)), mc1, ?_⟩
    refine (holEvalTo'_one_vis mc ms (.sharedMem .mappedWrite) ws1 ws2
      (fun newBytes => (mc1, mc.ffiInterfer 0 (n, newBytes, ms))) mc1 ms').mpr ?_
    refine ⟨hprog, hhalt, hcc, n, hfind, Or.inr (Or.inl ?_), ?_, ?_, rfl,
      hms.symm, rfl⟩
    · refine ⟨rfl, nb, ad, r, off, reg, pc', hlook, had, hguard,
        hshared, hvalid, hws1, hws2⟩
    · intro h
      cases h
    · exact hname.symm
  · rcases hdisj with ⟨⟨t, hname, htne⟩, hlook, hread⟩
    refine ⟨.extCall t, ws1, ws2,
      fun newBytes => (mc1, mc.ffiInterfer 0 (n, newBytes, ms)), mc1, ?_⟩
    refine (holEvalTo'_one_vis mc ms (.extCall t) ws1 ws2
      (fun newBytes => (mc1, mc.ffiInterfer 0 (n, newBytes, ms))) mc1 ms').mpr ?_
    refine ⟨hprog, hhalt, hcc, n, hfind, Or.inr (Or.inr ?_), ?_, ?_, rfl,
      hms.symm, rfl⟩
    · exact ⟨t, rfl, hlook, hread⟩
    · intro h
      injection h with ht
      exact htne ht
    · exact hname.symm

set_option maxHeartbeats 1600000 in
/-- HOL `eval_to'_1_ffi_evaluate`
    (`target_itreeEquivScript.sml:590-607`).  The proof unfolds each `Vis'`
    branch through `holEvaluate'` and is longer than 2x the HOL proof (disclosed
    in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "eval_to'_1_ffi_evaluate" 590 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_one_ffiEvaluate {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : List (BitVec 8) → MachineConfig width state projection × state)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi : HolFfiState σ)
    (h : holEvalTo' 1 mc ms = (.vis (s, conf, ws) f, mc', ms')) :
    (∃ ms'' ffi', holEvaluate' mc ffi 1 ms = (.timeOut, mc', ms'', ffi') ∧
        ffi' ≠ ffi) ∨
      ∃ out mc'', holEvaluate' mc ffi 1 ms =
        (.halt (.ffiOutcome out), mc'', ms', ffi) := by
  have hR := (holEvalTo'_one_vis mc ms s conf ws f mc' ms').mp h
  rcases hR with ⟨hprog, hhalt, hcc, n, hfind, hdisj, hsNe, hsName,
    hmc, hms, hf⟩
  rcases hdisj with hdisj | hdisj | hdisj
  · rcases hdisj with ⟨hs, nb, ad, r, off, reg, pc', hlook, had,
      hguard, hshared, hvalid, hconf, hws⟩
    have hn : holEl n mc.ffiNames = .sharedMem .mappedRead :=
      hsName.symm.trans hs
    have had' : mc.target.getReg ms r + off = ad := had.symm
    have hguardAll : (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
        mc.sharedAddresses ad ∧
          isValidMappedRead (mc.target.getPc ms) nb (HolAddr.addr r off)
            reg pc' mc.target ms mc.progAddresses :=
      ⟨hguard, hshared, hvalid⟩
    cases hcall : callFFIHOL ffi s conf ws with
    | ret newFfi newBytes =>
      have hcall' : callFFIHOL ffi (.sharedMem .mappedRead) [nb]
          (HolByte.wordToBytes ad false) = .ret newFfi newBytes := by
        simpa only [hs, hconf, hws] using hcall
      have hneName : s ≠ .extCall (MlString.implode []) := by
        rw [hs]
        intro h
        cases h
      have hneFfi : newFfi ≠ ffi := by
        intro hEq
        exact (callFFIHOL_ret_ioEvents_ne ffi newFfi s conf ws newBytes
          hcall hneName) (by rw [hEq])
      have hEval : holEvaluate' mc ffi 1 ms =
          (.timeOut, mc', mc.ffiInterfer 0 (n, newBytes, ms), newFfi) := by
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hn, hlook, had', if_pos hguardAll, hcall', hmc,
          applyOracleHOL]
      refine Or.inl ⟨mc.ffiInterfer 0 (n, newBytes, ms), newFfi,
        hEval, hneFfi⟩
    | final event =>
      have hcall' : callFFIHOL ffi (.sharedMem .mappedRead) [nb]
          (HolByte.wordToBytes ad false) = .final event := by
        simpa only [hs, hconf, hws] using hcall
      have hEval : holEvaluate' mc ffi 1 ms =
          (.halt (.ffiOutcome event), mc, ms, ffi) := by
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hn, hlook, had', if_pos hguardAll, hcall']
      refine Or.inr ⟨event, mc, ?_⟩
      rw [hEval, hms]
  · rcases hdisj with ⟨hs, nb, ad, r, off, reg, pc', hlook, had,
      hguard, hshared, hvalid, hconf, hws⟩
    have hn : holEl n mc.ffiNames = .sharedMem .mappedWrite :=
      hsName.symm.trans hs
    have had' : mc.target.getReg ms r + off = ad := had.symm
    have hguardAll : (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
        mc.sharedAddresses ad ∧
          isValidMappedWrite (mc.target.getPc ms) nb (HolAddr.addr r off)
            reg pc' mc.target ms mc.progAddresses :=
      ⟨hguard, hshared, hvalid⟩
    cases hcall : callFFIHOL ffi s conf ws with
    | ret newFfi newBytes =>
      have hcall' : callFFIHOL ffi (.sharedMem .mappedWrite) [nb]
          ((if nb = 0 then
              HolByte.wordToBytes (mc.target.getReg ms reg) false
            else HolByte.wordToBytesAux nb.toNat
              (mc.target.getReg ms reg) false) ++
            HolByte.wordToBytes ad false) = .ret newFfi newBytes := by
        simpa only [hs, hconf, hws] using hcall
      have hneName : s ≠ .extCall (MlString.implode []) := by
        rw [hs]
        intro h
        cases h
      have hneFfi : newFfi ≠ ffi := by
        intro hEq
        exact (callFFIHOL_ret_ioEvents_ne ffi newFfi s conf ws newBytes
          hcall hneName) (by rw [hEq])
      have hEval : holEvaluate' mc ffi 1 ms =
          (.timeOut, mc', mc.ffiInterfer 0 (n, newBytes, ms), newFfi) := by
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hn, hlook, had', if_pos hguardAll, hcall', hmc,
          applyOracleHOL]
      refine Or.inl ⟨mc.ffiInterfer 0 (n, newBytes, ms), newFfi,
        hEval, hneFfi⟩
    | final event =>
      have hcall' : callFFIHOL ffi (.sharedMem .mappedWrite) [nb]
          ((if nb = 0 then
              HolByte.wordToBytes (mc.target.getReg ms reg) false
            else HolByte.wordToBytesAux nb.toNat
              (mc.target.getReg ms reg) false) ++
            HolByte.wordToBytes ad false) = .final event := by
        simpa only [hs, hconf, hws] using hcall
      have hEval : holEvaluate' mc ffi 1 ms =
          (.halt (.ffiOutcome event), mc, ms, ffi) := by
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hn, hlook, had', if_pos hguardAll, hcall']
      refine Or.inr ⟨event, mc, ?_⟩
      rw [hEval, hms]
  · rcases hdisj with ⟨t, hs, hlook, hread⟩
    have hn : holEl n mc.ffiNames = .extCall t :=
      hsName.symm.trans hs
    cases hcall : callFFIHOL ffi s conf ws with
    | ret newFfi newBytes =>
      have hcall' : callFFIHOL ffi (.extCall t) conf ws =
          .ret newFfi newBytes := by
        simpa only [hs] using hcall
      have hneName : s ≠ .extCall (MlString.implode []) := hsNe
      have hneFfi : newFfi ≠ ffi := by
        intro hEq
        exact (callFFIHOL_ret_ioEvents_ne ffi newFfi s conf ws newBytes
          hcall hneName) (by rw [hEq])
      have hEval : holEvaluate' mc ffi 1 ms =
          (.timeOut, mc', mc.ffiInterfer 0 (n, newBytes, ms), newFfi) := by
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hn, hlook, hread, hcall', hmc, applyOracleHOL]
      refine Or.inl ⟨mc.ffiInterfer 0 (n, newBytes, ms), newFfi,
        hEval, hneFfi⟩
    | final event =>
      have hcall' : callFFIHOL ffi (.extCall t) conf ws = .final event := by
        simpa only [hs] using hcall
      have hEval : holEvaluate' mc ffi 1 ms =
          (.halt (.ffiOutcome event), mc, ms, ffi) := by
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hn, hlook, hread, hcall']
      refine Or.inr ⟨event, mc, ?_⟩
      rw [hEval, hms]

private theorem holEvaluate'_ioEventsPrefix_of_le {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) {a b : Nat} (hab : a ≤ b) :
    (holEvaluate' mc ffi a ms).2.2.2.ioEvents <+:
      (holEvaluate' mc ffi b ms).2.2.2.ioEvents := by
  have hb : b = a + (b - a) := by omega
  rw [hb, holEvaluate'_add_alt]
  rcases ha : holEvaluate' mc ffi a ms with ⟨r0, mc0, ms0, ffi0⟩
  dsimp only
  cases r0 with
  | timeOut =>
    dsimp only
    rcases hb' : holEvaluate' mc0 ffi0 (b - a) ms0 with ⟨r1, mc1, ms1, ffi1⟩
    have hmono := holEvaluate'_ioEventsMono mc0 ffi0 (b - a) ms0
      r1 mc1 ms1 ffi1 hb'
    exact hmono.1
  | error => exact List.prefix_refl _
  | halt o => exact List.prefix_refl _

set_option maxHeartbeats 800000 in
/-- HOL `lprefix_chain_evaluate'`
    (`target_itreeEquivScript.sml:1034-1046`).  The proof is longer than 2x the
    HOL proof because the event-prefix helper spells out the add-clock cases. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "lprefix_chain_evaluate'" 1034 (words_as_type_indexed_bitvec)]
theorem holLprefixChain_evaluate' {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (st : HolFfiState σ)
    (ms : state) :
    HolLList.lprefixChain (fun l : HolLList HolIoEvent => ∃ k : Nat,
      l = HolLList.fromList
        (holEvaluate' mc st k ms).2.2.2.ioEvents) := by
  apply HolLList.lprefixChain_intro
  intro a b ha hb
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨k', rfl⟩
  rcases le_total k k' with hle | hle
  · left
    rw [HolLList.lprefix_fromList]
    exact holEvaluate'_ioEventsPrefix_of_le mc st ms hle
  · right
    rw [HolLList.lprefix_fromList]
    exact holEvaluate'_ioEventsPrefix_of_le mc st ms hle

/-- Flapjack-only result mapping used to share the forward/reverse trace-prefix
    correspondence between HOL `trace_prefix_machine_error`,
    `trace_prefix_machine_halt` and `trace_prefix_machine_ffi_error`; it has no
    standalone HOL declaration. -/
private def holResultMachine : TargetItreeResult → MachineResult
  | .termination => .halt .success
  | .outOfMemory => .halt .resourceLimitHit
  | .error => .error
  | .finalFFI (s, conf, ws) out =>
      .halt (.ffiOutcome
        { name := s, configuration := conf, bytes := ws, outcome := out })

/-- Flapjack-only helper for the shared trace-prefix result theorem; no
    standalone HOL declaration. -/
private theorem holResultMachine_ne_timeOut (r : TargetItreeResult) :
    holResultMachine r ≠ .timeOut := by
  cases r with
  | termination => simp [holResultMachine]
  | outOfMemory => simp [holResultMachine]
  | error => simp [holResultMachine]
  | finalFFI p o => simp [holResultMachine]

/-- Flapjack-only helper for the shared trace-prefix result theorem; no
    standalone HOL declaration. -/
private theorem holResultMachine_eq_error_iff (r : TargetItreeResult) :
    holResultMachine r = .error ↔ r = .error := by
  cases r with
  | termination => simp [holResultMachine]
  | outOfMemory => simp [holResultMachine]
  | error => simp [holResultMachine]
  | finalFFI p o => simp [holResultMachine]

/-- Flapjack-only helper for the shared trace-prefix result theorem; no
    standalone HOL declaration. -/
private theorem holResultMachine_eq_halt_success_iff (r : TargetItreeResult) :
    holResultMachine r = .halt .success ↔ r = .termination := by
  cases r with
  | termination => simp [holResultMachine]
  | outOfMemory => simp [holResultMachine]
  | error => simp [holResultMachine]
  | finalFFI p o => simp [holResultMachine]

/-- Flapjack-only helper for the shared trace-prefix result theorem; no
    standalone HOL declaration. -/
private theorem holResultMachine_eq_halt_resourceLimitHit_iff
    (r : TargetItreeResult) :
    holResultMachine r = .halt .resourceLimitHit ↔ r = .outOfMemory := by
  cases r with
  | termination => simp [holResultMachine]
  | outOfMemory => simp [holResultMachine]
  | error => simp [holResultMachine]
  | finalFFI p o => simp [holResultMachine]

/-- Flapjack-only helper for the shared trace-prefix result theorem; no
    standalone HOL declaration. -/
private theorem holResultMachine_of_haltRel {r : TargetItreeResult}
    {outcome : HolOutcome} (h : holHaltRel r outcome) :
    holResultMachine r = .halt outcome := by
  cases r with
  | termination =>
      cases h
      simp [holResultMachine]
  | outOfMemory =>
      cases h
      simp [holResultMachine]
  | error => cases h
  | finalFFI p o => cases h

/-- Flapjack-only helper for the shared trace-prefix result theorem; no
    standalone HOL declaration. -/
private theorem holEvalTo'_ret_machine {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ms : state)
    (ffi : HolFfiState σ) (r : TargetItreeResult)
    (mc' : MachineConfig width state projection) (ms' : state)
    (h : holEvalTo' k mc ms = (.ret r, mc', ms')) :
    holEvaluate' mc ffi k ms = (holResultMachine r, mc', ms', ffi) := by
  cases r with
  | finalFFI p o =>
      exact (holEvalTo'_Ret_FinalFFI k mc ms p o mc' ms' h).elim
  | termination =>
      have hh := (holEvalTo'_evaluate'_haltRel .termination .success k mc ms
        mc' ms' ffi (by simp [holHaltRel])).mp h
      simpa [holResultMachine] using hh
  | outOfMemory =>
      have hh := (holEvalTo'_evaluate'_haltRel .outOfMemory .resourceLimitHit
        k mc ms mc' ms' ffi (by simp [holHaltRel])).mp h
      simpa [holResultMachine] using hh
  | error =>
      have hh := (holEvalTo'_evaluate'_error k mc ms mc' ms' ffi).mp h
      simpa [holResultMachine] using hh

/-- Flapjack-only helper decomposing the first non-`div` clock of `holEval`
    into a silent prefix and one `Vis` step; no standalone HOL declaration. -/
private theorem holEvalTo'_vis_decomp {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : List (BitVec 8) → MachineConfig width state projection × state)
    (h : holEval (mc, ms) = .vis (s, conf, ws) f) :
    ∃ (n : Nat) (mc0 : MachineConfig width state projection) (ms0 : state)
      (mc1 : MachineConfig width state projection) (ms1 : state),
      holEvalTo' n mc ms = (.div, mc0, ms0) ∧
      holEvalTo' 1 mc0 ms0 = (.vis (s, conf, ws) f, mc1, ms1) := by
  rw [holEval_alt_def] at h
  cases hopt : holOptionSome (fun k : Nat =>
      ∀ (mc' : MachineConfig width state projection) (ms' : state),
        holEvalTo' k mc ms ≠ (.div, mc', ms')) with
  | none => simp [hopt] at h
  | some k =>
      simp only [hopt] at h
      rcases hk : holEvalTo' k mc ms with ⟨tree, mcK, msK⟩
      rw [hk] at h
      simp only at h
      have hres : holEvalTo' k mc ms = (.vis (s, conf, ws) f, mcK, msK) := by
        rw [hk, h]
      have hmin := holEvalTo'_min k mc () ms (.vis (s, conf, ws) f, mcK, msK)
        ⟨hres, by simp⟩
      rcases hmin with ⟨k', hk'le, hk'res, hk'min⟩
      cases k' with
      | zero =>
          rw [holEvalTo'_zero] at hk'res
          cases hk'res
      | succ n =>
          have hdiv := hk'min n (Nat.lt_succ_self n)
          rcases hdiv with ⟨mc0, ms0, hdiv⟩
          have hstep := (holEvalTo'_step_alt mc ms n).2
          rw [hdiv] at hstep
          rw [hk'res] at hstep
          exact ⟨n, mc0, ms0, mcK, msK, hdiv, hstep.symm⟩

/-- Flapjack-only helper relating a one-step non-`div` tree to `holEval`; no
    standalone HOL declaration. -/
private theorem holEval_eq_of_evalTo_one {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (mc' : MachineConfig width state projection) (ms' : state)
    (t : HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
      (MachineConfig width state projection × state))
    (h : holEvalTo' 1 mc ms = (t, mc', ms')) (ht : t ≠ .div) :
    holEval (mc, ms) = t := by
  rw [holEval_alt_def]
  cases hopt : holOptionSome (fun k : Nat =>
      ∀ (mc' : MachineConfig width state projection) (ms' : state),
        holEvalTo' k mc ms ≠ (.div, mc', ms')) with
  | none =>
      have hnot := holOptionSome_none hopt 1
      push Not at hnot
      rcases hnot with ⟨mc0, ms0, hd⟩
      rw [h] at hd
      exact (ht (congrArg Prod.fst hd)).elim
  | some k =>
      have hkprop := holOptionSome_some hopt
      rcases hres : holEvalTo' k mc ms with ⟨treeK, mcK, msK⟩
      have htreeK : treeK ≠ .div := by
        intro hd
        exact hkprop mcK msK (by rw [hres, hd])
      have heq := holEvalTo'_agree 1 mc ms (t, mc', ms')
        (treeK, mcK, msK) k
        ⟨h, hres, by simpa using ht, by simpa using htreeK⟩
      have htEq : treeK = t := (congrArg Prod.fst heq).symm
      dsimp only
      rw [hres]
      exact htEq

/-- Flapjack-only helper splitting a non-identity returning `callFFIHOL` into
    its oracle result and updated state; no standalone HOL declaration. -/
private theorem callFFIHOL_ret_nonIdentity {σ : Type} (st : HolFfiState σ)
    (name : HolFfiName) (conf bytes : List (BitVec 8))
    (next : HolFfiState σ) (newBytes : List (BitVec 8))
    (hne : name ≠ .extCall (Flapjack.Basis.Pure.MlString.MlString.implode []))
    (h : callFFIHOL st name conf bytes = .ret next newBytes) :
    ∃ (ffiSt' : σ) (ws' : List (BitVec 8)),
      st.oracle name st.ffiState conf bytes = .ret ffiSt' ws' ∧
      newBytes = ws' ∧ ws'.length = bytes.length ∧
      next = { st with ffiState := ffiSt', ioEvents :=
          st.ioEvents ++
            [{ name := name, configuration := conf, bytes := bytes.zip ws' }] } := by
  unfold callFFIHOL at h
  rw [if_neg hne] at h
  cases hor : st.oracle name st.ffiState conf bytes with
  | final outcome =>
      simp only [hor] at h
      cases h
  | ret ffiSt' ws' =>
      simp only [hor] at h
      by_cases hlen : ws'.length = bytes.length
      · rw [if_pos hlen] at h
        simp only [HolFfiResult.ret.injEq] at h
        obtain ⟨hnext, hbytes⟩ := h
        exact ⟨ffiSt', ws', rfl, hbytes.symm, hlen, hnext.symm⟩
      · rw [if_neg hlen] at h
        exact absurd h (by simp)

/-- Flapjack-only helper splitting a final `callFFIHOL` result into the oracle
    branch and event fields; no standalone HOL declaration. -/
private theorem callFFIHOL_final_decomp {σ : Type} (st : HolFfiState σ)
    (name : HolFfiName) (conf bytes : List (BitVec 8))
    (event : HolFinalEvent)
    (h : callFFIHOL st name conf bytes = .final event) :
    event.name = name ∧ event.configuration = conf ∧ event.bytes = bytes ∧
      ((∃ out : HolFfiOutcome,
          st.oracle name st.ffiState conf bytes = .final out ∧
          event.outcome = out) ∨
       (∃ (ffiSt' : σ) (ws' : List (BitVec 8)),
          st.oracle name st.ffiState conf bytes = .ret ffiSt' ws' ∧
          ws'.length ≠ bytes.length ∧ event.outcome = .failed)) := by
  unfold callFFIHOL at h
  by_cases hid : name =
      .extCall (Flapjack.Basis.Pure.MlString.MlString.implode [])
  · rw [if_pos hid] at h
    cases h
  · rw [if_neg hid] at h
    cases hor : st.oracle name st.ffiState conf bytes with
    | final out =>
        simp only [hor] at h
        simp only [HolFfiResult.final.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl, Or.inl ⟨out, rfl, rfl⟩⟩
    | ret ffiSt' ws' =>
        simp only [hor] at h
        by_cases hlen : ws'.length = bytes.length
        · rw [if_pos hlen] at h
          cases h
        · rw [if_neg hlen] at h
          simp only [HolFfiResult.final.injEq] at h
          subst h
          exact ⟨rfl, rfl, rfl, Or.inr ⟨ffiSt', ws', rfl, hlen, rfl⟩⟩

/-- Flapjack-only helper computing one `Vis` step of `holEvaluate'` from a
    `callFFIHOL` result; no standalone HOL declaration. -/
private theorem holEvaluate'_one_vis_call {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (base : HolFfiState σ)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : List (BitVec 8) → MachineConfig width state projection × state)
    (mcV : MachineConfig width state projection) (msV : state)
    (hvis : holEvalTo' 1 mc ms = (.vis (s, conf, ws) f, mcV, msV)) :
    match callFFIHOL base s conf ws with
    | .ret newFfi newBytes =>
        holEvaluate' mc base 1 ms =
          (.timeOut, (f newBytes).1, (f newBytes).2, newFfi)
    | .final event =>
        holEvaluate' mc base 1 ms =
          (.halt (.ffiOutcome event), mc, ms, base) := by
  have hR := (holEvalTo'_one_vis mc ms s conf ws f mcV msV).mp hvis
  rcases hR with ⟨hprog, hhalt, hcc, n, hfind, hdisj, hne, hname, hmc,
    hms, hf⟩
  have hnEq : holEl n mc.ffiNames = s := hname.symm
  cases hcall : callFFIHOL base s conf ws with
  | ret newFfi newBytes =>
      dsimp only
      rcases hdisj with hdisj | hdisj | hdisj
      · rcases hdisj with ⟨hnameM, nb, ad, r, off, reg, pc', hlook, had,
          hguard, hshared, hvalid, hconf, hws⟩
        subst hnameM
        have hcall' : callFFIHOL base (.sharedMem .mappedRead) [nb]
            (HolByte.wordToBytes ad false) =
              .ret newFfi newBytes := by
          simpa only [hconf, hws] using hcall
        have hguardAll :
            (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
              mc.sharedAddresses ad ∧
                isValidMappedRead (mc.target.getPc ms) nb (HolAddr.addr r off)
                  reg pc' mc.target ms mc.progAddresses :=
          ⟨hguard, hshared, hvalid⟩
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hnEq, hlook, ← had, hcall', if_pos hguardAll,
          applyOracleHOL]
        rw [hf, hmc]
      · rcases hdisj with ⟨hnameM, nb, ad, r, off, reg, pc', hlook, had,
          hguard, hshared, hvalid, hconf, hws⟩
        subst hnameM
        have hcall' : callFFIHOL base (.sharedMem .mappedWrite) [nb]
            ((if nb = 0 then
                HolByte.wordToBytes (mc.target.getReg ms reg) false
              else HolByte.wordToBytesAux nb.toNat
                (mc.target.getReg ms reg) false) ++
              HolByte.wordToBytes ad false) =
                .ret newFfi newBytes := by
          simpa only [hconf, hws] using hcall
        have hguardAll :
            (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
              mc.sharedAddresses ad ∧
                isValidMappedWrite (mc.target.getPc ms) nb (HolAddr.addr r off)
                  reg pc' mc.target ms mc.progAddresses :=
          ⟨hguard, hshared, hvalid⟩
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hnEq, hlook, ← had, hcall', if_pos hguardAll,
          applyOracleHOL]
        rw [hf, hmc]
      · rcases hdisj with ⟨t, hnameE, hlook, hread⟩
        subst hnameE
        have hcall' : callFFIHOL base (.extCall t) conf ws =
            .ret newFfi newBytes := hcall
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hnEq, hlook, hread, hcall', applyOracleHOL]
        rw [hf, hmc]
  | final event =>
      dsimp only
      rcases hdisj with hdisj | hdisj | hdisj
      · rcases hdisj with ⟨hnameM, nb, ad, r, off, reg, pc', hlook, had,
          hguard, hshared, hvalid, hconf, hws⟩
        subst hnameM
        have hcall' : callFFIHOL base (.sharedMem .mappedRead) [nb]
            (HolByte.wordToBytes ad false) = .final event := by
          simpa only [hconf, hws] using hcall
        have hguardAll :
            (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
              mc.sharedAddresses ad ∧
                isValidMappedRead (mc.target.getPc ms) nb (HolAddr.addr r off)
                  reg pc' mc.target ms mc.progAddresses :=
          ⟨hguard, hshared, hvalid⟩
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hnEq, hlook, ← had, hcall', if_pos hguardAll]
      · rcases hdisj with ⟨hnameM, nb, ad, r, off, reg, pc', hlook, had,
          hguard, hshared, hvalid, hconf, hws⟩
        subst hnameM
        have hcall' : callFFIHOL base (.sharedMem .mappedWrite) [nb]
            ((if nb = 0 then
                HolByte.wordToBytes (mc.target.getReg ms reg) false
              else HolByte.wordToBytesAux nb.toNat
                (mc.target.getReg ms reg) false) ++
              HolByte.wordToBytes ad false) = .final event := by
          simpa only [hconf, hws] using hcall
        have hguardAll :
            (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
              mc.sharedAddresses ad ∧
                isValidMappedWrite (mc.target.getPc ms) nb (HolAddr.addr r off)
                  reg pc' mc.target ms mc.progAddresses :=
          ⟨hguard, hshared, hvalid⟩
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hnEq, hlook, ← had, hcall', if_pos hguardAll]
      · rcases hdisj with ⟨t, hnameE, hlook, hread⟩
        subst hnameE
        have hcall' : callFFIHOL base (.extCall t) conf ws = .final event :=
          hcall
        simp only [holEvaluate', if_neg hprog, if_neg hhalt, if_neg hcc,
          hfind, hnEq, hlook, hread, hcall']

/-- Flapjack-only helper for the `Oracle_return` branch of a one-step `Vis`;
    no standalone HOL declaration. -/
private theorem holEvaluate'_one_vis_oracle_ret {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (ffi : HolFfiState σ) (oracle : HolOracle σ) (ffiSt : σ)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : List (BitVec 8) → MachineConfig width state projection × state)
    (mcV : MachineConfig width state projection) (msV : state)
    (ffiSt' : σ) (ws' : List (BitVec 8))
    (hvis : holEvalTo' 1 mc ms = (.vis (s, conf, ws) f, mcV, msV))
    (hor : oracle s ffiSt conf ws = .ret ffiSt' ws')
    (hlen : ws'.length = ws.length) :
    holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } 1 ms =
      (.timeOut, (f ws').1, (f ws').2,
        { ffi with oracle := oracle, ffiState := ffiSt', ioEvents :=
          ffi.ioEvents ++ [HolIoEvent.mk s conf (ws.zip ws')] }) := by
  have hne : s ≠ .extCall (Flapjack.Basis.Pure.MlString.MlString.implode []) := by
    rcases (holEvalTo'_one_vis mc ms s conf ws f mcV msV).mp hvis with
      ⟨_, _, _, _, _, _, hne, _, _, _, _⟩
    exact hne
  have hcall := callFFIHOL_ret
    { ffi with oracle := oracle, ffiState := ffiSt } s conf ws ffiSt' ws'
    hne hor
  rw [if_pos hlen] at hcall
  have heval := holEvaluate'_one_vis_call mc ms
    { ffi with oracle := oracle, ffiState := ffiSt } s conf ws f mcV msV hvis
  rw [hcall] at heval
  simpa only using heval

/-- Flapjack-only helper for the `Oracle_final` branch of a one-step `Vis`;
    no standalone HOL declaration. -/
private theorem holEvaluate'_one_vis_oracle_final {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (ffi : HolFfiState σ) (oracle : HolOracle σ) (ffiSt : σ)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : List (BitVec 8) → MachineConfig width state projection × state)
    (mcV : MachineConfig width state projection) (msV : state)
    (outcome : HolFfiOutcome)
    (hvis : holEvalTo' 1 mc ms = (.vis (s, conf, ws) f, mcV, msV))
    (hor : oracle s ffiSt conf ws = .final outcome) :
    holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } 1 ms =
      (.halt (.ffiOutcome
        { name := s, configuration := conf, bytes := ws,
          outcome := outcome }), mc, ms,
        { ffi with oracle := oracle, ffiState := ffiSt }) := by
  have hne : s ≠ .extCall (Flapjack.Basis.Pure.MlString.MlString.implode []) := by
    rcases (holEvalTo'_one_vis mc ms s conf ws f mcV msV).mp hvis with
      ⟨_, _, _, _, _, _, hne, _, _, _, _⟩
    exact hne
  have hcall := callFFIHOL_final
    { ffi with oracle := oracle, ffiState := ffiSt } s conf ws outcome hne hor
  have heval := holEvaluate'_one_vis_call mc ms
    { ffi with oracle := oracle, ffiState := ffiSt } s conf ws f mcV msV hvis
  rw [hcall] at heval
  exact heval

/-- Flapjack-only helper for the length-mismatch `Oracle_return` branch of a
    one-step `Vis`; no standalone HOL declaration. -/
private theorem holEvaluate'_one_vis_oracle_mismatch {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (ffi : HolFfiState σ) (oracle : HolOracle σ) (ffiSt : σ)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : List (BitVec 8) → MachineConfig width state projection × state)
    (mcV : MachineConfig width state projection) (msV : state)
    (ffiSt' : σ) (ws' : List (BitVec 8))
    (hvis : holEvalTo' 1 mc ms = (.vis (s, conf, ws) f, mcV, msV))
    (hor : oracle s ffiSt conf ws = .ret ffiSt' ws')
    (hlen : ws'.length ≠ ws.length) :
    holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } 1 ms =
      (.halt (.ffiOutcome
        { name := s, configuration := conf, bytes := ws,
          outcome := .failed }), mc, ms,
        { ffi with oracle := oracle, ffiState := ffiSt }) := by
  have hne : s ≠ .extCall (Flapjack.Basis.Pure.MlString.MlString.implode []) := by
    rcases (holEvalTo'_one_vis mc ms s conf ws f mcV msV).mp hvis with
      ⟨_, _, _, _, _, _, hne, _, _, _, _⟩
    exact hne
  have hcall := callFFIHOL_ret
    { ffi with oracle := oracle, ffiState := ffiSt } s conf ws ffiSt' ws'
    hne hor
  rw [if_neg hlen] at hcall
  have heval := holEvaluate'_one_vis_call mc ms
    { ffi with oracle := oracle, ffiState := ffiSt } s conf ws f mcV msV hvis
  rw [hcall] at heval
  exact heval

/-- Flapjack-only list-prefix helper; no standalone HOL declaration. -/
private theorem list_eq_append_of_prefix {α : Type} {a b : List α}
    (h : a <+: b) : ∃ c, b = a ++ c := by
  unfold List.IsPrefix at h
  rcases h with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- Flapjack-only list-prefix cancellation helper; no standalone HOL declaration. -/
private theorem list_prefix_append_left_cancel {α : Type}
    (a b c : List α) (h : a ++ b <+: a ++ c) : b <+: c := by
  induction a with
  | nil => simpa using h
  | cons x xs ih =>
      rw [List.cons_append, List.cons_append, List.prefix_cons_inj] at h
      exact ih h

/-- HOL `mk_ffi_I` (`target_itreeEquivScript.sml:609`, `[local]`): HOL's local
    `mk_ffi` overload with the state's own oracle is the identity. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "mk_ffi_I" 609]
theorem holMkFfi_I {σ : Type} (ffi : HolFfiState σ) :
    { ffi with oracle := ffi.oracle, ffiState := ffi.ffiState } = ffi := rfl

/-- Flapjack-only list-append helper; no standalone HOL declaration. -/
private theorem list_append_eq_nil_of_append_eq_left {α : Type} {a b : List α}
    (h : a = a ++ b) : b = [] := by
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- Flapjack-only forward direction of the shared trace-prefix machine result
    theorem, used by the tagged HOL `trace_prefix_machine_error`,
    `trace_prefix_machine_halt` and `trace_prefix_machine_ffi_error` ports; no
    standalone HOL declaration. -/
private theorem holTracePrefix_machine_forward {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type} (n : Nat) :
    ∀ (mc : MachineConfig width state projection) (ms : state)
      (ffi : HolFfiState σ) (oracle : HolOracle σ) (ffiSt : σ)
      (io : List HolIoEvent) (r : TargetItreeResult),
      tracePrefix n (oracle, ffiSt) (holMachineSemItree (mc, ms)) =
          (io, some r) →
      ∃ (k : Nat) (mc' : MachineConfig width state projection) (ms' : state)
        (ffi' : HolFfiState σ),
        holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } k ms =
          (holResultMachine r, mc', ms', ffi') ∧
        ffi'.ioEvents = ffi.ioEvents ++ io := by
  induction n with
  | zero =>
      intro mc ms ffi oracle ffiSt io r h
      simp [tracePrefix] at h
  | succ n ih =>
      intro mc ms ffi oracle ffiSt io r h
      have htr := (holTracePrefixMachineSemItree oracle ffiSt mc ms n).2
      rw [htr] at h
      cases hEval : holEval (mc, ms) with
      | ret r0 =>
          simp only [hEval] at h
          obtain ⟨hio, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
          have hr0 : r0 = r := Option.some.inj hres
          have hio' : io = [] := hio.symm
          subst hio'
          rw [holEval_alt_def] at hEval
          cases hopt : holOptionSome (fun k : Nat =>
              ∀ (mc' : MachineConfig width state projection) (ms' : state),
                holEvalTo' k mc ms ≠ (.div, mc', ms')) with
          | none => simp [hopt] at hEval
          | some k =>
              simp only [hopt] at hEval
              rcases hk : holEvalTo' k mc ms with ⟨tree, mcK, msK⟩
              rw [hk] at hEval
              simp only at hEval
              have hkres : holEvalTo' k mc ms = (.ret r, mcK, msK) := by
                rw [hk, hEval, hr0]
              have hEvalM := holEvalTo'_ret_machine k mc ms
                { ffi with oracle := oracle, ffiState := ffiSt } r mcK msK hkres
              refine ⟨k, mcK, msK,
                { ffi with oracle := oracle, ffiState := ffiSt },
                hEvalM, ?_⟩
              simp
      | div =>
          simp only [hEval] at h
          obtain ⟨_, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
          cases hres
      | vis e f =>
          rcases e with ⟨s, conf, ws⟩
          simp only [hEval] at h
          cases hor : oracle s ffiSt conf ws with
          | final outcome =>
              simp only [hor] at h
              by_cases hn0 : n = 0
              · subst hn0
                simp at h
              · rw [if_neg hn0] at h
                obtain ⟨hio, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
                have hr : r = .finalFFI (s, conf, ws) outcome :=
                  (Option.some.inj hres).symm
                have hio' : io = [] := hio.symm
                subst hr
                subst hio'
                rcases holEvalTo'_vis_decomp mc ms s conf ws f hEval with
                  ⟨n0, mc0, ms0, mcV, msV, hdiv, hvis1⟩
                let base : HolFfiState σ :=
                  { ffi with oracle := oracle, ffiState := ffiSt }
                have hprefTime : holEvaluate' mc base n0 ms =
                    (.timeOut, mc0, ms0, base) :=
                  (holEvalTo'_evaluate'_timeout n0 mc ms mc0 ms0 base).mp hdiv
                have hstep := holEvaluate'_one_vis_oracle_final mc0 ms0 ffi
                  oracle ffiSt s conf ws f mcV msV outcome hvis1 hor
                have hcombined : holEvaluate' mc base (1 + n0) ms =
                    (.halt (.ffiOutcome
                      { name := s, configuration := conf, bytes := ws,
                        outcome := outcome }), mc0, ms0, base) := by
                  have hadd := holEvaluate'_add 1 n0 mc base ms
                  rw [hprefTime] at hadd
                  dsimp only at hadd
                  exact hadd.trans hstep
                refine ⟨1 + n0, mc0, ms0, base, ?_, ?_⟩
                · simpa [holResultMachine, base] using hcombined
                · simp [base]
          | ret ffiSt' ws' =>
              simp only [hor] at h
              by_cases hlen : ws.length = ws'.length
              · have hnot1 : ¬ (ws.length ≠ ws'.length ∧ n = 0) := by
                  intro hh
                  exact hh.1 hlen
                have hnot2 : ¬ (ws.length ≠ ws'.length) :=
                  fun hh => hh hlen
                rw [if_neg hnot1, if_neg hnot2] at h
                rcases htail : tracePrefix n (oracle, ffiSt')
                    (holMachineSemItree (f ws')) with ⟨ioTail, resTail⟩
                rw [htail] at h
                simp only at h
                obtain ⟨hio, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
                have hres' : resTail = some r := hres
                have htailR : tracePrefix n (oracle, ffiSt')
                    (holMachineSemItree ((f ws').1, (f ws').2)) =
                      (ioTail, some r) := by
                  have h1 : tracePrefix n (oracle, ffiSt')
                      (holMachineSemItree (f ws')) = (ioTail, some r) := by
                    rw [htail, hres']
                  simpa only using h1
                let ev : HolIoEvent := HolIoEvent.mk s conf (ws.zip ws')
                let ffi0 : HolFfiState σ :=
                  { ffi with ioEvents := ffi.ioEvents ++ [ev] }
                have hioEv : ev :: ioTail = io := by
                  simpa only [ev] using hio
                rcases ih (f ws').1 (f ws').2 ffi0 oracle ffiSt' ioTail r htailR
                  with ⟨k, mcTail', msTail', ffiTail, hEvalTail, hEventsTail⟩
                rcases holEvalTo'_vis_decomp mc ms s conf ws f hEval with
                  ⟨n0, mc0, ms0, mcV, msV, hdiv, hvis1⟩
                let base : HolFfiState σ :=
                  { ffi with oracle := oracle, ffiState := ffiSt }
                have hprefTime : holEvaluate' mc base n0 ms =
                    (.timeOut, mc0, ms0, base) :=
                  (holEvalTo'_evaluate'_timeout n0 mc ms mc0 ms0 base).mp hdiv
                have hstep := holEvaluate'_one_vis_oracle_ret mc0 ms0 ffi
                  oracle ffiSt s conf ws f mcV msV ffiSt' ws' hvis1 hor
                  hlen.symm
                have hstep' : holEvaluate' mc0 base 1 ms0 =
                    (.timeOut, (f ws').1, (f ws').2,
                      { ffi with oracle := oracle, ffiState := ffiSt', ioEvents :=
                        ffi.ioEvents ++ [ev] }) := by
                  simpa only [base, ev] using hstep
                have hEvalTail' :
                    holEvaluate' ((f ws').1)
                      { ffi with oracle := oracle, ffiState := ffiSt', ioEvents :=
                        ffi.ioEvents ++ [ev] }
                      k ((f ws').2) =
                        (holResultMachine r, mcTail', msTail', ffiTail) := by
                  simpa only [ffi0] using hEvalTail
                have hclock : holEvaluate' mc base (1 + n0) ms =
                    (.timeOut, (f ws').1, (f ws').2,
                      { ffi with oracle := oracle, ffiState := ffiSt', ioEvents :=
                        ffi.ioEvents ++ [ev] }) := by
                  have hadd := holEvaluate'_add 1 n0 mc base ms
                  rw [hprefTime] at hadd
                  dsimp only at hadd
                  exact hadd.trans hstep'
                have hcomb : holEvaluate' mc base ((1 + n0) + k) ms =
                    (holResultMachine r, mcTail', msTail', ffiTail) := by
                  have hadd := holEvaluate'_add_alt (1 + n0) k mc base ms
                  rw [hclock] at hadd
                  simpa only [hEvalTail'] using hadd
                have hevEq : ffi0.ioEvents ++ ioTail = ffi.ioEvents ++ io := by
                  dsimp only [ffi0]
                  rw [List.append_assoc, List.singleton_append, hioEv]
                refine ⟨(1 + n0) + k, mcTail', msTail', ffiTail, ?_, ?_⟩
                · simpa only [base] using hcomb
                · exact hEventsTail.trans hevEq
              · have hlen_ne : ws.length ≠ ws'.length := hlen
                have hlen_ne' : ws'.length ≠ ws.length :=
                  fun hh => hlen_ne hh.symm
                by_cases hn0 : n = 0
                · subst hn0
                  have hcond : ws.length ≠ ws'.length ∧ 0 = 0 :=
                    ⟨hlen_ne, rfl⟩
                  rw [if_pos hcond] at h
                  obtain ⟨_, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
                  cases hres
                · have hnot1 : ¬ (ws.length ≠ ws'.length ∧ n = 0) := by
                    intro hh
                    exact hn0 hh.2
                  rw [if_neg hnot1, if_pos hlen_ne] at h
                  obtain ⟨hio, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
                  have hr : r = .finalFFI (s, conf, ws) .failed :=
                    (Option.some.inj hres).symm
                  have hio' : io = [] := hio.symm
                  subst hr
                  subst hio'
                  rcases holEvalTo'_vis_decomp mc ms s conf ws f hEval with
                    ⟨n0, mc0, ms0, mcV, msV, hdiv, hvis1⟩
                  let base : HolFfiState σ :=
                    { ffi with oracle := oracle, ffiState := ffiSt }
                  have hprefTime : holEvaluate' mc base n0 ms =
                      (.timeOut, mc0, ms0, base) :=
                    (holEvalTo'_evaluate'_timeout n0 mc ms mc0 ms0 base).mp hdiv
                  have hstep := holEvaluate'_one_vis_oracle_mismatch mc0 ms0 ffi
                    oracle ffiSt s conf ws f mcV msV ffiSt' ws' hvis1 hor
                    hlen_ne'
                  have hcombined : holEvaluate' mc base (1 + n0) ms =
                      (.halt (.ffiOutcome
                        { name := s, configuration := conf, bytes := ws,
                          outcome := .failed }), mc0, ms0, base) := by
                    have hadd := holEvaluate'_add 1 n0 mc base ms
                    rw [hprefTime] at hadd
                    dsimp only at hadd
                    exact hadd.trans hstep
                  refine ⟨1 + n0, mc0, ms0, base, ?_, ?_⟩
                  · simpa [holResultMachine, base] using hcombined
                  · simp [base]

/-- Flapjack-only reverse direction of the shared trace-prefix machine result
    theorem, used by the tagged HOL `trace_prefix_machine_error`,
    `trace_prefix_machine_halt` and `trace_prefix_machine_ffi_error` ports; no
    standalone HOL declaration. -/
private theorem holTracePrefix_machine_reverse {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type} (k : Nat) :
    ∀ (mc : MachineConfig width state projection) (ms : state)
      (ffi : HolFfiState σ) (oracle : HolOracle σ) (ffiSt : σ)
      (io : List HolIoEvent) (r : TargetItreeResult)
      (mc' : MachineConfig width state projection) (ms' : state)
      (ffi' : HolFfiState σ),
      holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } k ms =
          (holResultMachine r, mc', ms', ffi') →
      ffi'.ioEvents = ffi.ioEvents ++ io →
      ∃ n, tracePrefix n (oracle, ffiSt) (holMachineSemItree (mc, ms)) =
        (io, some r) := by
  induction k with
  | zero =>
      intro mc ms ffi oracle ffiSt io r mc' ms' ffi' hEval hEvents
      simp only [holEvaluate'] at hEval
      have hfst : MachineResult.timeOut = holResultMachine r :=
        congrArg Prod.fst hEval
      exact (holResultMachine_ne_timeOut r hfst.symm).elim
  | succ k ih =>
      intro mc ms ffi oracle ffiSt io r mc' ms' ffi' hEval hEvents
      let base : HolFfiState σ :=
        { ffi with oracle := oracle, ffiState := ffiSt }
      rw [(holEvaluate'_step mc base ms k).2] at hEval
      rcases hstep : holEvaluate' mc base 1 ms with ⟨res, mc1, ms1, ffi1⟩
      rw [hstep] at hEval
      cases res with
      | timeOut =>
          dsimp only at hEval
          by_cases hsame : ffi1 = base
          · have hstepBase : holEvaluate' mc base 1 ms =
                (.timeOut, mc1, ms1, base) := by
              rw [hstep, hsame]
            have hdiv : holEvalTo' 1 mc ms = (.div, mc1, ms1) :=
              (holEvalTo'_evaluate'_timeout 1 mc ms mc1 ms1 base).mpr hstepBase
            have hprefix := holEval_prefix 1 mc ms mc1 ms1 hdiv
            have hmach := holMachineSemItree_eq mc mc1 ms ms1 hprefix
            have hEvalTail : holEvaluate' mc1 base k ms1 =
                (holResultMachine r, mc', ms', ffi') := by
              simpa only [hsame] using hEval
            rcases ih mc1 ms1 ffi oracle ffiSt io r mc' ms' ffi'
                hEvalTail hEvents with ⟨n, hn⟩
            refine ⟨n, ?_⟩
            rw [hmach]
            exact hn
          · have hne : ffi1 ≠ base := hsame
            have hR :=
              (holEvaluate'_one_ffiChanged mc base ms .timeOut mc1 ms1 ffi1).mp
                ⟨hstep, hne⟩
            rcases hR with ⟨_, hprog, hhalt, hcc, hmc1, n, ws1, ws2, l,
              hfind, hdisj, hcall, hms1⟩
            have hnameNe : holEl n mc.ffiNames ≠
                .extCall (Flapjack.Basis.Pure.MlString.MlString.implode []) := by
              rcases hdisj with hd | hd | hd
              · rcases hd with ⟨hnam, rest⟩
                rw [hnam]
                intro h
                cases h
              · rcases hd with ⟨hnam, rest⟩
                rw [hnam]
                intro h
                cases h
              · rcases hd with ⟨⟨t, hnam, htne⟩, rest⟩
                rw [hnam]
                intro h
                injection h with hEq
                exact htne hEq
            have hdec := callFFIHOL_ret_nonIdentity base
              (holEl n mc.ffiNames) ws1 ws2 ffi1 l hnameNe hcall
            rcases hdec with ⟨ffiSt', ws', hor, hlEq, hlen', hffi1Eq⟩
            have hor' : oracle (holEl n mc.ffiNames) ffiSt ws1 ws2 =
                .ret ffiSt' ws' := by
              simpa only [base] using hor
            let fvis : List (BitVec 8) →
                MachineConfig width state projection × state :=
              fun newBytes =>
                ({ mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer },
                  mc.ffiInterfer 0 (n, newBytes, ms))
            have hvis1 : holEvalTo' 1 mc ms =
                (.vis (holEl n mc.ffiNames, ws1, ws2) fvis,
                  { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer },
                  ms) := by
              refine (holEvalTo'_one_vis mc ms (holEl n mc.ffiNames) ws1 ws2
                fvis { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
                ms).mpr ?_
              refine ⟨hprog, hhalt, hcc, n, hfind, ?_, hnameNe, rfl, rfl,
                rfl, rfl⟩
              rcases hdisj with hd | hd | hd
              · rcases hd with ⟨hnam, nb, ad, r, off, reg, pc', hlook, had,
                  hguard, hshared, hvalid, hws1, hws2⟩
                refine Or.inl ⟨hnam, nb, ad, r, off, reg, pc', hlook, had,
                  hguard, hshared, hvalid, hws1, hws2⟩
              · rcases hd with ⟨hnam, nb, ad, r, off, reg, pc', hlook, had,
                  hguard, hshared, hvalid, hws1, hws2⟩
                refine Or.inr (Or.inl ⟨hnam, nb, ad, r, off, reg, pc', hlook,
                  had, hguard, hshared, hvalid, hws1, hws2⟩)
              · rcases hd with ⟨⟨t, hnam, htne⟩, hlook, hread⟩
                exact Or.inr (Or.inr ⟨t, hnam, hlook, hread⟩)
            have hEvalVis : holEval (mc, ms) =
                .vis (holEl n mc.ffiNames, ws1, ws2) fvis :=
              holEval_eq_of_evalTo_one mc ms
                { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer } ms
                (.vis (holEl n mc.ffiNames, ws1, ws2) fvis) hvis1 (by simp)
            have hms1' : ms1 = mc.ffiInterfer 0 (n, ws', ms) := by
              rw [hms1, hlEq]
            have hvisApply : fvis ws' = (mc1, ms1) := by
              dsimp only [fvis]
              rw [hmc1, hms1']
            let ev : HolIoEvent :=
              HolIoEvent.mk (holEl n mc.ffiNames) ws1 (ws2.zip ws')
            let ffi0 : HolFfiState σ :=
              { ffi with ioEvents := ffi.ioEvents ++ [ev] }
            have hffi1Eq' : ffi1 =
                { ffi0 with oracle := oracle, ffiState := ffiSt' } := by
              rw [hffi1Eq]
            have hEvalTail : holEvaluate' mc1
                { ffi0 with oracle := oracle, ffiState := ffiSt' } k ms1 =
                  (holResultMachine r, mc', ms', ffi') := by
              rw [hffi1Eq'] at hEval
              exact hEval
            have hffi1io : ffi1.ioEvents = ffi.ioEvents ++ [ev] := by
              rw [hffi1Eq]
            have hprefix : ffi.ioEvents ++ [ev] <+: ffi.ioEvents ++ io := by
              have hmono := holEvaluate'_ioEventsMono mc1 ffi1 k ms1
                (holResultMachine r) mc' ms' ffi' hEval
              have hpre := hmono.1
              rw [hffi1io, hEvents] at hpre
              exact hpre
            have hprefEv : [ev] <+: io :=
              list_prefix_append_left_cancel ffi.ioEvents [ev] io hprefix
            obtain ⟨ioTail, hioeq0⟩ := list_eq_append_of_prefix hprefEv
            have hioEq' : io = ev :: ioTail := by
              simpa only [List.singleton_append] using hioeq0
            have hEventsTail : ffi'.ioEvents = ffi0.ioEvents ++ ioTail := by
              rw [hEvents, hioEq']
              dsimp only [ffi0]
              rw [List.append_assoc]
              simp only [List.singleton_append]
            rcases ih mc1 ms1 ffi0 oracle ffiSt' ioTail r mc' ms' ffi'
                hEvalTail hEventsTail with ⟨m, hm⟩
            have htrStep := (holTracePrefixMachineSemItree oracle ffiSt
              mc ms m).2
            refine ⟨m + 1, ?_⟩
            rw [htrStep]
            simp only [hEvalVis, hor']
            have hlen2 : ws2.length = ws'.length := hlen'.symm
            have hne1 : ¬ (ws2.length ≠ ws'.length ∧ m = 0) := by
              intro hh
              exact hh.1 hlen2
            have hne2 : ¬ (ws2.length ≠ ws'.length) :=
              fun hh => hh hlen2
            rw [if_neg hne1, if_neg hne2]
            rw [hvisApply, hm]
            rw [hioEq']
      | error =>
          dsimp only at hEval
          have hresEq : holResultMachine r = .error :=
            (congrArg Prod.fst hEval).symm
          have hffi1Eq : ffi1 = ffi' := by
            exact congrArg (fun p : MachineResult ×
              MachineConfig width state projection × state × HolFfiState σ =>
                p.2.2.2) hEval
          have hffiBase : ffi1 = base :=
            (holEvaluate'_one_ffiUnchanged mc base ms .error mc1 ms1 ffi1
              ⟨hstep, by simp⟩).symm
          have hffi'Base : ffi' = base := hffi1Eq.symm.trans hffiBase
          have hioAppend : ffi.ioEvents = ffi.ioEvents ++ io := by
            have h := hEvents
            rw [hffi'Base] at h
            simpa only [base] using h
          have hioNil : io = [] :=
            list_append_eq_nil_of_append_eq_left hioAppend
          have hr : r = .error := (holResultMachine_eq_error_iff r).mp hresEq
          subst hr
          have hstepBase : holEvaluate' mc base 1 ms =
              (.error, mc1, ms1, base) := by
            rw [hstep, hffiBase]
          have hEvalTo : holEvalTo' 1 mc ms = (.ret .error, mc1, ms1) :=
            (holEvalTo'_one_error_iff mc base ms mc1 ms1).mpr hstepBase
          have hHolEval : holEval (mc, ms) = .ret .error :=
            holEval_eq_of_evalTo_one mc ms mc1 ms1 (.ret .error) hEvalTo
              (by simp)
          have htr := (holTracePrefixMachineSemItree oracle ffiSt mc ms 0).2
          refine ⟨1, ?_⟩
          change tracePrefix (0 + 1) (oracle, ffiSt)
            (holMachineSemItree (mc, ms)) = (io, some .error)
          rw [htr]
          simp [hHolEval, hioNil]
      | halt outcome =>
          dsimp only at hEval
          have hresEq : holResultMachine r = .halt outcome :=
            (congrArg Prod.fst hEval).symm
          have hffi1Eq : ffi1 = ffi' := by
            exact congrArg (fun p : MachineResult ×
              MachineConfig width state projection × state × HolFfiState σ =>
                p.2.2.2) hEval
          have hffiBase : ffi1 = base :=
            (holEvaluate'_one_ffiUnchanged mc base ms (.halt outcome) mc1 ms1
              ffi1 ⟨hstep, by simp⟩).symm
          have hffi'Base : ffi' = base := hffi1Eq.symm.trans hffiBase
          have hioAppend : ffi.ioEvents = ffi.ioEvents ++ io := by
            have h := hEvents
            rw [hffi'Base] at h
            simpa only [base] using h
          have hioNil : io = [] :=
            list_append_eq_nil_of_append_eq_left hioAppend
          cases outcome with
          | success =>
              have hr : r = .termination :=
                (holResultMachine_eq_halt_success_iff r).mp hresEq
              subst hr
              have hstepBase : holEvaluate' mc base 1 ms =
                  (.halt .success, mc1, ms1, base) := by
                rw [hstep, hffiBase]
              have hEvalTo : holEvalTo' 1 mc ms =
                  (.ret .termination, mc1, ms1) :=
                (holEvalTo'_one_halt_iff mc base ms .termination mc1 ms1
                  .success (by simp [holHaltRel])).mpr hstepBase
              have hHolEval : holEval (mc, ms) = .ret .termination :=
                holEval_eq_of_evalTo_one mc ms mc1 ms1 (.ret .termination)
                  hEvalTo (by simp)
              have htr := (holTracePrefixMachineSemItree oracle ffiSt mc ms 0).2
              refine ⟨1, ?_⟩
              change tracePrefix (0 + 1) (oracle, ffiSt)
                (holMachineSemItree (mc, ms)) = (io, some .termination)
              rw [htr]
              simp [hHolEval, hioNil]
          | resourceLimitHit =>
              have hr : r = .outOfMemory :=
                (holResultMachine_eq_halt_resourceLimitHit_iff r).mp hresEq
              subst hr
              have hstepBase : holEvaluate' mc base 1 ms =
                  (.halt .resourceLimitHit, mc1, ms1, base) := by
                rw [hstep, hffiBase]
              have hEvalTo : holEvalTo' 1 mc ms =
                  (.ret .outOfMemory, mc1, ms1) :=
                (holEvalTo'_one_halt_iff mc base ms .outOfMemory mc1 ms1
                  .resourceLimitHit (by simp [holHaltRel])).mpr hstepBase
              have hHolEval : holEval (mc, ms) = .ret .outOfMemory :=
                holEval_eq_of_evalTo_one mc ms mc1 ms1 (.ret .outOfMemory)
                  hEvalTo (by simp)
              have htr := (holTracePrefixMachineSemItree oracle ffiSt mc ms 0).2
              refine ⟨1, ?_⟩
              change tracePrefix (0 + 1) (oracle, ffiSt)
                (holMachineSemItree (mc, ms)) = (io, some .outOfMemory)
              rw [htr]
              simp [hHolEval, hioNil]
          | ffiOutcome event =>
              cases r with
              | termination => simp [holResultMachine] at hresEq
              | outOfMemory => simp [holResultMachine] at hresEq
              | error => simp [holResultMachine] at hresEq
              | finalFFI p o =>
                  rcases p with ⟨sR, confR, wsR⟩
                  have hevent :
                      ({ name := sR, configuration := confR, bytes := wsR,
                          outcome := o } : HolFinalEvent) = event := by
                    simp only [holResultMachine] at hresEq
                    injection hresEq with hout
                    injection hout
                  have hstepBase : holEvaluate' mc base 1 ms =
                      (.halt (.ffiOutcome event), mc1, ms1, base) := by
                    rw [hstep, hffiBase]
                  have hR := (holEvaluate'_one_ffiFailed mc base ms event
                    mc1 ms1 base).mp hstepBase
                  rcases hR with ⟨hprog, hhalt, hcc, hmsEq, hmcEq, _,
                    n, ws1, ws2, hfind, hdisj, hcallFin⟩
                  have hnameNe : holEl n mc.ffiNames ≠
                      .extCall (Flapjack.Basis.Pure.MlString.MlString.implode []) := by
                    rcases hdisj with hd | hd | hd
                    · rcases hd with ⟨hnam, rest⟩
                      rw [hnam]
                      intro h
                      cases h
                    · rcases hd with ⟨hnam, rest⟩
                      rw [hnam]
                      intro h
                      cases h
                    · rcases hd with ⟨⟨t, hnam, htne⟩, rest⟩
                      rw [hnam]
                      intro h
                      injection h with hEq
                      exact htne hEq
                  let fvis : List (BitVec 8) →
                      MachineConfig width state projection × state :=
                    fun newBytes =>
                      ({ mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer },
                        mc.ffiInterfer 0 (n, newBytes, ms))
                  have hvis1 : holEvalTo' 1 mc ms =
                      (.vis (holEl n mc.ffiNames, ws1, ws2) fvis,
                        { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer },
                        ms) := by
                    refine (holEvalTo'_one_vis mc ms (holEl n mc.ffiNames)
                      ws1 ws2 fvis
                      { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
                      ms).mpr ?_
                    refine ⟨hprog, hhalt, hcc, n, hfind, ?_, hnameNe, rfl,
                      rfl, rfl, rfl⟩
                    rcases hdisj with hd | hd | hd
                    · rcases hd with ⟨hnam, nb, ad, r, off, reg, pc', hlook,
                        had, hguard, hshared, hvalid, hws1, hws2⟩
                      refine Or.inl ⟨hnam, nb, ad, r, off, reg, pc', hlook,
                        had, hguard, hshared, hvalid, hws1, hws2⟩
                    · rcases hd with ⟨hnam, nb, ad, r, off, reg, pc', hlook,
                        had, hguard, hshared, hvalid, hws1, hws2⟩
                      refine Or.inr (Or.inl ⟨hnam, nb, ad, r, off, reg, pc',
                        hlook, had, hguard, hshared, hvalid, hws1, hws2⟩)
                    · rcases hd with ⟨⟨t, hnam, htne⟩, hlook, hread⟩
                      exact Or.inr (Or.inr ⟨t, hnam, hlook, hread⟩)
                  have hEvalVis : holEval (mc, ms) =
                      .vis (holEl n mc.ffiNames, ws1, ws2) fvis :=
                    holEval_eq_of_evalTo_one mc ms
                      { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
                      ms (.vis (holEl n mc.ffiNames, ws1, ws2) fvis) hvis1
                      (by simp)
                  rcases callFFIHOL_final_decomp base (holEl n mc.ffiNames)
                    ws1 ws2 event hcallFin with
                    ⟨hnameEv, hconfEv, hbytesEv, houtCases⟩
                  have hsEq : holEl n mc.ffiNames = sR :=
                    hnameEv.symm.trans
                      (congrArg HolFinalEvent.name hevent).symm
                  have hconfEq : ws1 = confR :=
                    hconfEv.symm.trans
                      (congrArg HolFinalEvent.configuration hevent).symm
                  have hwsEq : ws2 = wsR :=
                    hbytesEv.symm.trans
                      (congrArg HolFinalEvent.bytes hevent).symm
                  have houtEq : event.outcome = o :=
                    (congrArg HolFinalEvent.outcome hevent).symm
                  have htr2 := (holTracePrefixMachineSemItree oracle ffiSt
                    mc ms 1).2
                  refine ⟨2, ?_⟩
                  change tracePrefix (1 + 1) (oracle, ffiSt)
                    (holMachineSemItree (mc, ms)) =
                      (io, some (.finalFFI (sR, confR, wsR) o))
                  rw [htr2]
                  simp only [hEvalVis]
                  have h10 : (1 : Nat) ≠ 0 := by decide
                  rcases houtCases with ⟨out, horF, houtVal⟩ |
                    ⟨ffiSt', ws', horR, hmism, houtFail⟩
                  · have horF' : oracle (holEl n mc.ffiNames) ffiSt
                        ws1 ws2 = .final out := by
                      simpa only [base] using horF
                    rw [horF']
                    dsimp only
                    rw [if_neg h10]
                    rw [hsEq, hconfEq, hwsEq, ← houtVal, houtEq, hioNil]
                  · have horR' : oracle (holEl n mc.ffiNames) ffiSt
                        ws1 ws2 = .ret ffiSt' ws' := by
                      simpa only [base] using horR
                    have hmism' : ws2.length ≠ ws'.length :=
                      fun hh => hmism hh.symm
                    have hfirst : ¬ (ws2.length ≠ ws'.length ∧ 1 = 0) := by
                      intro hh
                      exact h10 hh.2
                    rw [horR']
                    dsimp only
                    rw [if_neg hfirst, if_pos hmism']
                    rw [hsEq, hconfEq, hwsEq, ← houtFail, ← houtEq,
                      hioNil]

/-- HOL `trace_prefix_machine_error`
    (`target_itreeEquivScript.sml:615-694`).  The proof uses the shared forward
    and reverse trace-prefix helpers, which are longer than 2x the HOL proof
    (disclosed beside the private helpers and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "trace_prefix_machine_error" 615 (words_as_type_indexed_bitvec)]
theorem holTracePrefix_machine_error {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (oracle : HolOracle σ) (ffiSt : σ)
    (mc : MachineConfig width state projection) (ms : state)
    (io : List HolIoEvent) (ffi : HolFfiState σ) :
    (∃ n, tracePrefix n (oracle, ffiSt) (holMachineSemItree (mc, ms)) =
        (io, some .error)) ↔
      ∃ (k : Nat) (mc' : MachineConfig width state projection) (ms' : state)
        (ffi' : HolFfiState σ),
        holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } k ms =
          (.error, mc', ms', ffi') ∧
        ffi'.ioEvents = ffi.ioEvents ++ io := by
  constructor
  · intro h
    rcases h with ⟨n, hn⟩
    rcases holTracePrefix_machine_forward n mc ms ffi oracle ffiSt io .error hn
      with ⟨k, mc', ms', ffi', hEval, hEvents⟩
    exact ⟨k, mc', ms', ffi', hEval, hEvents⟩
  · intro h
    rcases h with ⟨k, mc', ms', ffi', hEval, hEvents⟩
    exact holTracePrefix_machine_reverse k mc ms ffi oracle ffiSt io .error
      mc' ms' ffi' hEval hEvents

/-- HOL `trace_prefix_machine_halt`
    (`target_itreeEquivScript.sml:696-776`).  The proof uses the shared forward
    and reverse trace-prefix helpers, which are longer than 2x the HOL proof
    (disclosed beside the private helpers and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "trace_prefix_machine_halt" 696 (words_as_type_indexed_bitvec)]
theorem holTracePrefix_machine_halt {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (r : TargetItreeResult) (h : HolOutcome)
    (oracle : HolOracle σ) (ffiSt : σ)
    (mc : MachineConfig width state projection) (ms : state)
    (io : List HolIoEvent) (ffi : HolFfiState σ)
    (hrel : holHaltRel r h) :
    (∃ n, tracePrefix n (oracle, ffiSt) (holMachineSemItree (mc, ms)) =
        (io, some r)) ↔
      ∃ (k : Nat) (mc' : MachineConfig width state projection) (ms' : state)
        (ffi' : HolFfiState σ),
        holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } k ms =
          (.halt h, mc', ms', ffi') ∧
        ffi'.ioEvents = ffi.ioEvents ++ io := by
  constructor
  · intro htr
    rcases htr with ⟨n, hn⟩
    rcases holTracePrefix_machine_forward n mc ms ffi oracle ffiSt io r hn with
      ⟨k, mc', ms', ffi', hEval, hEvents⟩
    rw [holResultMachine_of_haltRel hrel] at hEval
    exact ⟨k, mc', ms', ffi', hEval, hEvents⟩
  · intro h
    rcases h with ⟨k, mc', ms', ffi', hEval, hEvents⟩
    have hEval' : holEvaluate' mc
        { ffi with oracle := oracle, ffiState := ffiSt } k ms =
          (holResultMachine r, mc', ms', ffi') := by
      rw [holResultMachine_of_haltRel hrel]
      exact hEval
    exact holTracePrefix_machine_reverse k mc ms ffi oracle ffiSt io r
      mc' ms' ffi' hEval' hEvents

/-- HOL `trace_prefix_machine_ffi_error`
    (`target_itreeEquivScript.sml:778-881`).  The proof uses the shared forward
    and reverse trace-prefix helpers, which are longer than 2x the HOL proof
    (disclosed beside the private helpers and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "trace_prefix_machine_ffi_error" 778 (words_as_type_indexed_bitvec)]
theorem holTracePrefix_machine_ffiError {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (oracle : HolOracle σ) (ffiSt : σ)
    (mc : MachineConfig width state projection) (ms : state)
    (io : List HolIoEvent)
    (s : HolFfiName) (conf ws : List (BitVec 8)) (out : HolFfiOutcome)
    (ffi : HolFfiState σ) :
    (∃ n, tracePrefix n (oracle, ffiSt) (holMachineSemItree (mc, ms)) =
        (io, some (.finalFFI (s, conf, ws) out))) ↔
      ∃ (k : Nat) (mc' : MachineConfig width state projection) (ms' : state)
        (ffi' : HolFfiState σ),
        holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } k ms =
          (.halt (.ffiOutcome
            { name := s, configuration := conf, bytes := ws, outcome := out }),
            mc', ms', ffi') ∧
        ffi'.ioEvents = ffi.ioEvents ++ io := by
  constructor
  · intro h
    rcases h with ⟨n, hn⟩
    rcases holTracePrefix_machine_forward n mc ms ffi oracle ffiSt io
        (.finalFFI (s, conf, ws) out) hn with
      ⟨k, mc', ms', ffi', hEval, hEvents⟩
    exact ⟨k, mc', ms', ffi', hEval, hEvents⟩
  · intro h
    rcases h with ⟨k, mc', ms', ffi', hEval, hEvents⟩
    exact holTracePrefix_machine_reverse k mc ms ffi oracle ffiSt io
      (.finalFFI (s, conf, ws) out) mc' ms' ffi' hEval hEvents

/-- HOL `trace_prefix_machine_error_alt`
    (`target_itreeEquivScript.sml:1026`, `[local]`): the specialized
    `trace_prefix_machine_error` with the FFI state's own oracle and state. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "trace_prefix_machine_error_alt" 1026 (words_as_type_indexed_bitvec)]
theorem holTracePrefix_machine_error_alt {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (ffi : HolFfiState σ)
    (mc : MachineConfig width state projection) (ms : state)
    (io : List HolIoEvent) :
    (∃ n, tracePrefix n (ffi.oracle, ffi.ffiState)
        (holMachineSemItree (mc, ms)) = (io, some .error)) ↔
      ∃ (k : Nat) (mc' : MachineConfig width state projection) (ms' : state)
        (ffi' : HolFfiState σ),
        holEvaluate' mc
            { ffi with oracle := ffi.oracle, ffiState := ffi.ffiState } k ms =
          (.error, mc', ms', ffi') ∧
        ffi'.ioEvents = ffi.ioEvents ++ io :=
  holTracePrefix_machine_error ffi.oracle ffi.ffiState mc ms io ffi

/-- HOL `trace_prefix_machine_halt_alt`
    (`target_itreeEquivScript.sml:1022`, `[local]`): the specialized
    `trace_prefix_machine_halt` with the FFI state's own oracle and state. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "trace_prefix_machine_halt_alt" 1022 (words_as_type_indexed_bitvec)]
theorem holTracePrefix_machine_halt_alt {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (r : TargetItreeResult) (h : HolOutcome) (ffi : HolFfiState σ)
    (mc : MachineConfig width state projection) (ms : state)
    (io : List HolIoEvent) (hrel : holHaltRel r h) :
    (∃ n, tracePrefix n (ffi.oracle, ffi.ffiState)
        (holMachineSemItree (mc, ms)) = (io, some r)) ↔
      ∃ (k : Nat) (mc' : MachineConfig width state projection) (ms' : state)
        (ffi' : HolFfiState σ),
        holEvaluate' mc
            { ffi with oracle := ffi.oracle, ffiState := ffi.ffiState } k ms =
          (.halt h, mc', ms', ffi') ∧
        ffi'.ioEvents = ffi.ioEvents ++ io :=
  holTracePrefix_machine_halt r h ffi.oracle ffi.ffiState mc ms io ffi hrel

/-- HOL `trace_prefix_machine_ffi_error_alt`
    (`target_itreeEquivScript.sml:1030`, `[local]`): the specialized
    `trace_prefix_machine_ffi_error` with the FFI state's own oracle and
    state. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "trace_prefix_machine_ffi_error_alt" 1030 (words_as_type_indexed_bitvec)]
theorem holTracePrefix_machine_ffiError_alt {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (ffi : HolFfiState σ)
    (mc : MachineConfig width state projection) (ms : state)
    (io : List HolIoEvent)
    (s : HolFfiName) (conf ws : List (BitVec 8)) (out : HolFfiOutcome) :
    (∃ n, tracePrefix n (ffi.oracle, ffi.ffiState)
        (holMachineSemItree (mc, ms)) =
          (io, some (.finalFFI (s, conf, ws) out))) ↔
      ∃ (k : Nat) (mc' : MachineConfig width state projection) (ms' : state)
        (ffi' : HolFfiState σ),
        holEvaluate' mc
            { ffi with oracle := ffi.oracle, ffiState := ffi.ffiState } k ms =
          (.halt (.ffiOutcome
            { name := s, configuration := conf, bytes := ws, outcome := out }),
            mc', ms', ffi') ∧
        ffi'.ioEvents = ffi.ioEvents ++ io :=
  holTracePrefix_machine_ffiError ffi.oracle ffi.ffiState mc ms io
    s conf ws out ffi

/-- HOL `trace_prefix_evaluate'_io_events`
    (`target_itreeEquivScript.sml:883-935`).  The proof spells out the silent
    prefix and one-step FFI cases; it is longer than 2x the HOL proof (disclosed
    beside the declaration and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "trace_prefix_evaluate'_io_events" 883 (words_as_type_indexed_bitvec)]
theorem holTracePrefix_evaluate'_ioEvents {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (n : Nat) (oracle : HolOracle σ) (ffi : HolFfiState σ) (ffiSt : σ)
    (mc : MachineConfig width state projection) (ms : state)
    (io : List HolIoEvent) :
    tracePrefix n (oracle, ffiSt) (holMachineSemItree (mc, ms)) = (io, none) →
    ∃ (k : Nat) (mc' : MachineConfig width state projection) (ms' : state)
      (ffi' : HolFfiState σ),
      holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } k ms =
        (.timeOut, mc', ms', ffi') ∧
      ffi'.ioEvents = ffi.ioEvents ++ io := by
  induction n generalizing oracle ffi ffiSt mc ms io with
  | zero =>
      intro h
      simp [tracePrefix] at h
      have hio' : io = [] := h
      subst hio'
      refine ⟨0, mc, ms,
        { ffi with oracle := oracle, ffiState := ffiSt }, rfl, ?_⟩
      simp
  | succ n ih =>
      intro h
      have htr := (holTracePrefixMachineSemItree oracle ffiSt mc ms n).2
      rw [htr] at h
      cases hEval : holEval (mc, ms) with
      | ret r0 =>
          simp only [hEval] at h
          obtain ⟨_, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
          cases hres
      | div =>
          simp only [hEval] at h
          obtain ⟨hio, _⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
          have hio' : io = [] := hio.symm
          subst hio'
          refine ⟨0, mc, ms,
            { ffi with oracle := oracle, ffiState := ffiSt }, rfl, ?_⟩
          simp
      | vis e f =>
          rcases e with ⟨s, conf, ws⟩
          simp only [hEval] at h
          cases hor : oracle s ffiSt conf ws with
          | final outcome =>
              simp only [hor] at h
              by_cases hn0 : n = 0
              · subst hn0
                obtain ⟨hio, _⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
                have hio' : io = [] := hio.symm
                subst hio'
                refine ⟨0, mc, ms,
                  { ffi with oracle := oracle, ffiState := ffiSt }, rfl, ?_⟩
                simp
              · rw [if_neg hn0] at h
                obtain ⟨_, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
                cases hres
          | ret ffiSt' ws' =>
              simp only [hor] at h
              by_cases hlen : ws.length = ws'.length
              · have hnot1 : ¬ (ws.length ≠ ws'.length ∧ n = 0) := by
                  intro hh
                  exact hh.1 hlen
                have hnot2 : ¬ (ws.length ≠ ws'.length) :=
                  fun hh => hh hlen
                rw [if_neg hnot1, if_neg hnot2] at h
                rcases htail : tracePrefix n (oracle, ffiSt')
                    (holMachineSemItree (f ws')) with ⟨ioTail, resTail⟩
                rw [htail] at h
                simp only at h
                obtain ⟨hio, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
                have hres' : resTail = none := hres
                have htailNone : tracePrefix n (oracle, ffiSt')
                    (holMachineSemItree ((f ws').1, (f ws').2)) =
                      (ioTail, none) := by
                  have h1 : tracePrefix n (oracle, ffiSt')
                      (holMachineSemItree (f ws')) = (ioTail, none) := by
                    rw [htail, hres']
                  simpa only using h1
                let ev : HolIoEvent := HolIoEvent.mk s conf (ws.zip ws')
                let ffi0 : HolFfiState σ :=
                  { ffi with ioEvents := ffi.ioEvents ++ [ev] }
                have hioEv : ev :: ioTail = io := by
                  simpa only [ev] using hio
                rcases ih oracle ffi0 ffiSt' (f ws').1 (f ws').2 ioTail
                    htailNone with
                  ⟨k, mcTail', msTail', ffiTail, hEvalTail, hEventsTail⟩
                rcases holEvalTo'_vis_decomp mc ms s conf ws f hEval with
                  ⟨n0, mc0, ms0, mcV, msV, hdiv, hvis1⟩
                let base : HolFfiState σ :=
                  { ffi with oracle := oracle, ffiState := ffiSt }
                have hprefTime : holEvaluate' mc base n0 ms =
                    (.timeOut, mc0, ms0, base) :=
                  (holEvalTo'_evaluate'_timeout n0 mc ms mc0 ms0 base).mp hdiv
                have hstep := holEvaluate'_one_vis_oracle_ret mc0 ms0 ffi
                  oracle ffiSt s conf ws f mcV msV ffiSt' ws' hvis1 hor
                  hlen.symm
                have hstep' : holEvaluate' mc0 base 1 ms0 =
                    (.timeOut, (f ws').1, (f ws').2,
                      { ffi with oracle := oracle, ffiState := ffiSt', ioEvents :=
                        ffi.ioEvents ++ [ev] }) := by
                  simpa only [base, ev] using hstep
                have hEvalTail' :
                    holEvaluate' ((f ws').1)
                      { ffi with oracle := oracle, ffiState := ffiSt', ioEvents :=
                        ffi.ioEvents ++ [ev] }
                      k ((f ws').2) = (.timeOut, mcTail', msTail', ffiTail) := by
                  simpa only [ffi0] using hEvalTail
                have hclock : holEvaluate' mc base (1 + n0) ms =
                    (.timeOut, (f ws').1, (f ws').2,
                      { ffi with oracle := oracle, ffiState := ffiSt', ioEvents :=
                        ffi.ioEvents ++ [ev] }) := by
                  have hadd := holEvaluate'_add 1 n0 mc base ms
                  rw [hprefTime] at hadd
                  dsimp only at hadd
                  exact hadd.trans hstep'
                have hcomb : holEvaluate' mc base ((1 + n0) + k) ms =
                    (.timeOut, mcTail', msTail', ffiTail) := by
                  have hadd := holEvaluate'_add_alt (1 + n0) k mc base ms
                  rw [hclock] at hadd
                  simpa only [hEvalTail'] using hadd
                have hevEq : ffi0.ioEvents ++ ioTail = ffi.ioEvents ++ io := by
                  dsimp only [ffi0]
                  rw [List.append_assoc, List.singleton_append, hioEv]
                refine ⟨(1 + n0) + k, mcTail', msTail', ffiTail, ?_, ?_⟩
                · simpa only [base] using hcomb
                · exact hEventsTail.trans hevEq
              · have hlen_ne : ws.length ≠ ws'.length := hlen
                by_cases hn0 : n = 0
                · subst hn0
                  have hcond : ws.length ≠ ws'.length ∧ 0 = 0 :=
                    ⟨hlen_ne, rfl⟩
                  rw [if_pos hcond] at h
                  obtain ⟨hio, _⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
                  have hio' : io = [] := hio.symm
                  subst hio'
                  refine ⟨0, mc, ms,
                    { ffi with oracle := oracle, ffiState := ffiSt }, rfl, ?_⟩
                  simp
                · have hnot1 : ¬ (ws.length ≠ ws'.length ∧ n = 0) := by
                    intro hh
                    exact hn0 hh.2
                  rw [if_neg hnot1, if_pos hlen_ne] at h
                  obtain ⟨_, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
                  cases hres

/-- HOL `evaluate'_trace_prefix_io_events`
    (`target_itreeEquivScript.sml:937-964`).  The proof spells out the changed
    one-step FFI branch and is longer than 2x the HOL proof (disclosed beside
    the declaration and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_trace_prefix_io_events" 937 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_tracePrefix_ioEvents {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type} :
    ∀ (k : Nat) (mc : MachineConfig width state projection)
      (ffi : HolFfiState σ) (ms : state)
      (mc' : MachineConfig width state projection)
      (ms' : state) (ffi' : HolFfiState σ),
      holEvaluate' mc ffi k ms = (.timeOut, mc', ms', ffi') →
      ∃ (n : Nat) (io : List HolIoEvent),
        tracePrefix n (ffi.oracle, ffi.ffiState) (holMachineSemItree (mc, ms)) =
          (io, none) ∧
        ffi'.ioEvents = ffi.ioEvents ++ io := by
  intro k
  induction k with
  | zero =>
      intro mc ffi ms mc' ms' ffi' hEval
      simp only [holEvaluate'] at hEval
      simp only [Prod.mk.injEq] at hEval
      rcases hEval with ⟨_, hmc, hms, hffi⟩
      refine ⟨0, [], ?_, ?_⟩
      · simp [tracePrefix]
      · rw [← hffi]
        simp
  | succ k ih =>
      intro mc ffi ms mc' ms' ffi' hEval
      rw [(holEvaluate'_step mc ffi ms k).2] at hEval
      rcases hstep : holEvaluate' mc ffi 1 ms with ⟨res, mc1, ms1, ffi1⟩
      rw [hstep] at hEval
      cases res with
      | error =>
          dsimp only at hEval
          have hfst : MachineResult.error = .timeOut := congrArg Prod.fst hEval
          cases hfst
      | halt o =>
          dsimp only at hEval
          have hfst : MachineResult.halt o = .timeOut := congrArg Prod.fst hEval
          cases hfst
      | timeOut =>
          dsimp only at hEval
          by_cases hsame : ffi1 = ffi
          · have hstepBase : holEvaluate' mc ffi 1 ms =
                (.timeOut, mc1, ms1, ffi) := by
              rw [hstep, hsame]
            have hdiv : holEvalTo' 1 mc ms = (.div, mc1, ms1) :=
              (holEvalTo'_evaluate'_timeout 1 mc ms mc1 ms1 ffi).mpr hstepBase
            have hprefix := holEval_prefix 1 mc ms mc1 ms1 hdiv
            have hmach := holMachineSemItree_eq mc mc1 ms ms1 hprefix
            rcases ih mc1 ffi1 ms1 mc' ms' ffi' hEval with
              ⟨n, io, htrace, hevents⟩
            refine ⟨n, io, ?_, ?_⟩
            · rw [hmach]
              simpa only [hsame] using htrace
            · simpa only [hsame] using hevents
          · have hne : ffi1 ≠ ffi := hsame
            have hR :=
              (holEvaluate'_one_ffiChanged mc ffi ms .timeOut mc1 ms1 ffi1).mp
                ⟨hstep, hne⟩
            rcases hR with ⟨_, hprog, hhalt, hcc, hmc1, n, ws1, ws2, l,
              hfind, hdisj, hcall, hms1⟩
            have hnameNe : holEl n mc.ffiNames ≠
                .extCall (Flapjack.Basis.Pure.MlString.MlString.implode []) := by
              rcases hdisj with hd | hd | hd
              · rcases hd with ⟨hnam, rest⟩
                rw [hnam]
                intro h
                cases h
              · rcases hd with ⟨hnam, rest⟩
                rw [hnam]
                intro h
                cases h
              · rcases hd with ⟨⟨t, hnam, htne⟩, rest⟩
                rw [hnam]
                intro h
                injection h with hEq
                exact htne hEq
            have hdec := callFFIHOL_ret_nonIdentity ffi
              (holEl n mc.ffiNames) ws1 ws2 ffi1 l hnameNe hcall
            rcases hdec with ⟨ffiSt', ws', hor, hlEq, hlen', hffi1Eq⟩
            let fvis : List (BitVec 8) →
                MachineConfig width state projection × state :=
              fun newBytes =>
                ({ mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer },
                  mc.ffiInterfer 0 (n, newBytes, ms))
            have hvis1 : holEvalTo' 1 mc ms =
                (.vis (holEl n mc.ffiNames, ws1, ws2) fvis,
                  { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer },
                  ms) := by
              refine (holEvalTo'_one_vis mc ms (holEl n mc.ffiNames) ws1 ws2
                fvis { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
                ms).mpr ?_
              refine ⟨hprog, hhalt, hcc, n, hfind, ?_, hnameNe, rfl, rfl,
                rfl, rfl⟩
              rcases hdisj with hd | hd | hd
              · rcases hd with ⟨hnam, nb, ad, r, off, reg, pc', hlook, had,
                  hguard, hshared, hvalid, hws1, hws2⟩
                refine Or.inl ⟨hnam, nb, ad, r, off, reg, pc', hlook, had,
                  hguard, hshared, hvalid, hws1, hws2⟩
              · rcases hd with ⟨hnam, nb, ad, r, off, reg, pc', hlook, had,
                  hguard, hshared, hvalid, hws1, hws2⟩
                refine Or.inr (Or.inl ⟨hnam, nb, ad, r, off, reg, pc', hlook,
                  had, hguard, hshared, hvalid, hws1, hws2⟩)
              · rcases hd with ⟨⟨t, hnam, htne⟩, hlook, hread⟩
                exact Or.inr (Or.inr ⟨t, hnam, hlook, hread⟩)
            have hEvalVis : holEval (mc, ms) =
                .vis (holEl n mc.ffiNames, ws1, ws2) fvis :=
              holEval_eq_of_evalTo_one mc ms
                { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer } ms
                (.vis (holEl n mc.ffiNames, ws1, ws2) fvis) hvis1 (by simp)
            have hms1' : ms1 = mc.ffiInterfer 0 (n, ws', ms) := by
              rw [hms1, hlEq]
            have hvisApply : fvis ws' = (mc1, ms1) := by
              dsimp only [fvis]
              rw [hmc1, hms1']
            let ev : HolIoEvent :=
              HolIoEvent.mk (holEl n mc.ffiNames) ws1 (ws2.zip ws')
            rcases ih mc1 ffi1 ms1 mc' ms' ffi' hEval with
              ⟨m, ioTail, htraceTail, hEventsTailIH⟩
            have htraceTail' : tracePrefix m (ffi.oracle, ffiSt')
                (holMachineSemItree (mc1, ms1)) = (ioTail, none) := by
              rw [hffi1Eq] at htraceTail
              simpa only using htraceTail
            have hEventsOuter :
                ffi'.ioEvents = ffi.ioEvents ++ (ev :: ioTail) := by
              rw [hEventsTailIH, hffi1Eq]
              dsimp only [ev]
              rw [List.append_assoc]
              simp only [List.singleton_append]
            have htrStep := (holTracePrefixMachineSemItree (ffi.oracle)
              (ffi.ffiState) mc ms m).2
            refine ⟨m + 1, ev :: ioTail, ?_, hEventsOuter⟩
            rw [htrStep]
            simp only [hEvalVis, hor]
            have hlen2 : ws2.length = ws'.length := hlen'.symm
            have hne1 : ¬ (ws2.length ≠ ws'.length ∧ m = 0) := by
              intro hh
              exact hh.1 hlen2
            have hne2 : ¬ (ws2.length ≠ ws'.length) :=
              fun hh => hh hlen2
            rw [if_neg hne1, if_neg hne2]
            rw [hvisApply, htraceTail']

/-- Flapjack-only helper lifting a non-timeout `holEvaluate'` result to its
    `TargetItreeResult` and trace prefix; no standalone HOL declaration. -/
private theorem holResultMachine_surjective_nonTimeOut (res : MachineResult)
    (hne : res ≠ .timeOut) :
    ∃ r : TargetItreeResult, holResultMachine r = res := by
  cases res with
  | timeOut => exact (hne rfl).elim
  | error => exact ⟨.error, rfl⟩
  | halt outcome =>
      cases outcome with
      | success => exact ⟨.termination, rfl⟩
      | resourceLimitHit => exact ⟨.outOfMemory, rfl⟩
      | ffiOutcome event =>
          rcases event with ⟨ename, econf, ebytes, eout⟩
          exact ⟨.finalFFI (ename, econf, ebytes) eout, rfl⟩

/-- Flapjack-only helper lifting a non-timeout `holEvaluate'` result to a trace
    prefix; no standalone HOL declaration. -/
private theorem holTracePrefix_some_of_eval_nonTimeout {width : Nat}
    [NeZero width] {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (ffi : HolFfiState σ) (oracle : HolOracle σ) (ffiSt : σ)
    (k : Nat) (res : MachineResult)
    (mc' : MachineConfig width state projection) (ms' : state)
    (ffi' : HolFfiState σ)
    (hres : holEvaluate' mc
        { ffi with oracle := oracle, ffiState := ffiSt } k ms =
          (res, mc', ms', ffi'))
    (hne : res ≠ .timeOut) :
    ∃ (r : TargetItreeResult) (n : Nat) (io : List HolIoEvent),
      tracePrefix n (oracle, ffiSt) (holMachineSemItree (mc, ms)) =
        (io, some r) ∧
      ffi'.ioEvents = ffi.ioEvents ++ io := by
  obtain ⟨r, hr⟩ := holResultMachine_surjective_nonTimeOut res hne
  have hmono := holEvaluate'_ioEventsMono mc
    { ffi with oracle := oracle, ffiState := ffiSt } k ms res mc' ms' ffi' hres
  have hpre : ffi.ioEvents <+: ffi'.ioEvents := by
    simpa only using hmono.1
  obtain ⟨io, hioeq⟩ := list_eq_append_of_prefix hpre
  have hEvalR : holEvaluate' mc
      { ffi with oracle := oracle, ffiState := ffiSt } k ms =
        (holResultMachine r, mc', ms', ffi') := by
    rw [hr]
    exact hres
  obtain ⟨n, hn⟩ := holTracePrefix_machine_reverse k mc ms ffi oracle ffiSt io r
    mc' ms' ffi' hEvalR hioeq
  exact ⟨r, n, io, hn, hioeq⟩

/-- HOL `evaluate'_trace_prefix_diverge`
    (`target_itreeEquivScript.sml:966-1020`).  The proof uses the machine
    result trace-prefix lemmas and is longer than 2x the HOL proof (disclosed
    beside the declaration and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_trace_prefix_diverge" 966 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_tracePrefix_diverge {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (oracle : HolOracle σ) (ffiSt : σ)
    (mc : MachineConfig width state projection) (ms : state)
    (ffi : HolFfiState σ) :
    (∀ n : Nat, ∃ io : List HolIoEvent,
        tracePrefix n (oracle, ffiSt) (holMachineSemItree (mc, ms)) =
          (io, none)) ↔
      ∀ k : Nat, ∃ (mc' : MachineConfig width state projection) (ms' : state)
        (ffi' : HolFfiState σ),
        holEvaluate' mc { ffi with oracle := oracle, ffiState := ffiSt } k ms =
          (.timeOut, mc', ms', ffi') := by
  constructor
  · intro hall k
    rcases hres : holEvaluate' mc
        { ffi with oracle := oracle, ffiState := ffiSt } k ms with
      ⟨res, mc', ms', ffi'⟩
    by_cases hto : res = .timeOut
    · subst hto
      exact ⟨mc', ms', ffi', rfl⟩
    · rcases holTracePrefix_some_of_eval_nonTimeout mc ms ffi oracle ffiSt k
          res mc' ms' ffi' hres hto with ⟨r, n, io, hn, _⟩
      rcases hall n with ⟨io', hn'⟩
      rw [hn'] at hn
      obtain ⟨_, hnone⟩ := Prod.mk.injEq _ _ _ _ |>.mp hn
      cases hnone
  · intro hall n
    rcases htrace : tracePrefix n (oracle, ffiSt)
        (holMachineSemItree (mc, ms)) with ⟨io, resOpt⟩
    cases resOpt with
    | none => exact ⟨io, rfl⟩
    | some r =>
        rcases holTracePrefix_machine_forward n mc ms ffi oracle ffiSt io r
            htrace with ⟨k, mc', ms', ffi', hEval, _⟩
        rcases hall k with ⟨mc'', ms'', ffi'', hEvalT⟩
        rw [hEvalT] at hEval
        have hfst : MachineResult.timeOut = holResultMachine r :=
          congrArg Prod.fst hEval
        exact (holResultMachine_ne_timeOut r hfst.symm).elim

/-- Flapjack-only helper translating a `evaluateTargetHOL` result to its
    `holEvaluate'` witness; no standalone HOL declaration. -/
private theorem evaluateTargetHOL_result_iff_holEvaluate' {width : Nat}
    [NeZero width] {state projection : Type} {σ : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (res : MachineResult) (ms' : state) (ffi' : HolFfiState σ) :
    evaluateTargetHOL mc ffi k ms = (res, ms', ffi') ↔
      ∃ mc' : MachineConfig width state projection,
        holEvaluate' mc ffi k ms = (res, mc', ms', ffi') := by
  constructor
  · intro h
    rcases hq : holEvaluate' mc ffi k ms with ⟨r0, mc0, ms0, ffi0⟩
    have hproj : evaluateTargetHOL mc ffi k ms = (r0, ms0, ffi0) := by
      rw [holEvaluate_evaluate', hq]
    rw [hproj] at h
    obtain ⟨hr, hms, hffi⟩ := Prod.mk.injEq _ _ _ _ |>.mp h
    refine ⟨mc0, ?_⟩
    rw [hr]
  · rintro ⟨mc', hq⟩
    rw [holEvaluate_evaluate', hq]

/-- Flapjack-only helper translating all-clock timeout predicates between
    `evaluateTargetHOL` and `holEvaluate'`; no standalone HOL declaration. -/
private theorem holEvaluate'_timeOut_all_iff {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) :
    (∀ k : Nat, ∃ ms' ffi',
        evaluateTargetHOL mc ffi k ms = (.timeOut, ms', ffi')) ↔
      ∀ k : Nat, ∃ (mc' : MachineConfig width state projection) (ms' : state)
        (ffi' : HolFfiState σ),
        holEvaluate' mc ffi k ms = (.timeOut, mc', ms', ffi') := by
  constructor
  · intro h k
    rcases h k with ⟨ms', ffi', hEval⟩
    rcases (evaluateTargetHOL_result_iff_holEvaluate' k mc ffi ms .timeOut
        ms' ffi').mp hEval with ⟨mc', hEval'⟩
    exact ⟨mc', ms', ffi', hEval'⟩
  · intro h k
    rcases h k with ⟨mc', ms', ffi', hEval⟩
    refine ⟨ms', ffi', ?_⟩
    exact (evaluateTargetHOL_result_iff_holEvaluate' k mc ffi ms .timeOut
      ms' ffi').mpr ⟨mc', hEval⟩

attribute [local instance] Classical.propDecidable

/-- HOL `itree_machine_semantics`
    (`target_itreeEquivScript.sml:1048-1144`).  The proof uses the shared
    trace-prefix correspondence lemmas and is longer than 2x the HOL proof
    (disclosed beside the declaration and in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "itree_machine_semantics" 1048 (words_as_type_indexed_bitvec)]
theorem holItree_machine_semantics {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (ms : state) (outcome : HolOutcome) (io_list : List HolIoEvent)
    (io_trace : HolLList HolIoEvent) :
    (machineSemHOL mc ffi ms (.terminate outcome io_list) ↔
      ∃ (n : Nat) (io : List HolIoEvent) (res : TargetItreeResult),
        tracePrefix n (ffi.oracle, ffi.ffiState) (holMachineSemItree (mc, ms)) =
          (io, some res) ∧
        io_list = ffi.ioEvents ++ io ∧
        if outcome = .success then res = .termination
        else if outcome = .resourceLimitHit then res = .outOfMemory
        else ∃ (s : HolFfiName) (conf ws : List (BitVec 8))
          (f : HolFfiOutcome),
          outcome = .ffiOutcome
            { name := s, configuration := conf, bytes := ws, outcome := f } ∧
          res = .finalFFI (s, conf, ws) f) ∧
    (machineSemHOL mc ffi ms (.diverge io_trace) ↔
      (∀ n : Nat, ∃ io : List HolIoEvent,
        tracePrefix n (ffi.oracle, ffi.ffiState) (holMachineSemItree (mc, ms)) =
          (io, none)) ∧
      HolLList.lprefixLub
        (fun ll : HolLList HolIoEvent => ∃ io : List HolIoEvent,
          (∃ n res, tracePrefix n (ffi.oracle, ffi.ffiState)
            (holMachineSemItree (mc, ms)) = (io, res)) ∧
          HolLList.fromList (ffi.ioEvents ++ io) = ll) io_trace) ∧
    (machineSemHOL mc ffi ms .fail ↔
      ∃ (n : Nat) (io : List HolIoEvent),
        tracePrefix n (ffi.oracle, ffi.ffiState) (holMachineSemItree (mc, ms)) =
          (io, some .error)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hterm : machineSemHOL mc ffi ms (.terminate outcome io_list) ↔
        ∃ (k : Nat) (mc' : MachineConfig width state projection) (ms' : state)
          (ffi' : HolFfiState σ),
          holEvaluate' mc ffi k ms = (.halt outcome, mc', ms', ffi') ∧
          ffi'.ioEvents = io_list := by
      constructor
      · intro h
        simp only [machineSemHOL] at h
        rcases h with ⟨k, ms', ffi', hEvalT, hEvents⟩
        rcases (evaluateTargetHOL_result_iff_holEvaluate' k mc ffi ms
            (.halt outcome) ms' ffi').mp hEvalT with ⟨mc', hEval⟩
        exact ⟨k, mc', ms', ffi', hEval, hEvents⟩
      · intro h
        rcases h with ⟨k, mc', ms', ffi', hEval, hEvents⟩
        simp only [machineSemHOL]
        refine ⟨k, ms', ffi', ?_, hEvents⟩
        exact (evaluateTargetHOL_result_iff_holEvaluate' k mc ffi ms
          (.halt outcome) ms' ffi').mpr ⟨mc', hEval⟩
    rw [hterm]
    clear hterm
    cases outcome with
    | success =>
        simp only [if_pos trivial]
        constructor
        · intro h
          rcases h with ⟨k, mc', ms', ffi', hEval, hEvents⟩
          have hpre : ffi.ioEvents <+: ffi'.ioEvents := by
            have hm := holEvaluate'_ioEventsMono mc ffi k ms
              (.halt .success) mc' ms' ffi' hEval
            simpa only using hm.1
          obtain ⟨io, hioeq⟩ := list_eq_append_of_prefix hpre
          have hioList : io_list = ffi.ioEvents ++ io := by
            rw [← hEvents]
            exact hioeq
          have hEvalW : holEvaluate' mc
              { ffi with oracle := ffi.oracle, ffiState := ffi.ffiState }
              k ms = (.halt .success, mc', ms', ffi') := hEval
          have htr := (holTracePrefix_machine_halt .termination .success
            ffi.oracle ffi.ffiState mc ms io ffi
            (by simp [holHaltRel])).mpr ⟨k, mc', ms', ffi', hEvalW, hioeq⟩
          rcases htr with ⟨n, hn⟩
          exact ⟨n, io, .termination, hn, hioList, rfl⟩
        · intro h
          rcases h with ⟨n, io, res, htrace, hioList, hres⟩
          have hr : res = .termination := hres
          rw [hr] at htrace
          have htr := (holTracePrefix_machine_halt .termination .success
            ffi.oracle ffi.ffiState mc ms io ffi
            (by simp [holHaltRel])).mp ⟨n, htrace⟩
          rcases htr with ⟨k, mc', ms', ffi', hEvalW, hEvents⟩
          refine ⟨k, mc', ms', ffi', ?_, ?_⟩
          · exact hEvalW
          · exact hEvents.trans hioList.symm
    | resourceLimitHit =>
        have hneq : HolOutcome.resourceLimitHit ≠ .success := by
          intro h
          cases h
        simp only [if_neg hneq, if_pos trivial]
        constructor
        · intro h
          rcases h with ⟨k, mc', ms', ffi', hEval, hEvents⟩
          have hpre : ffi.ioEvents <+: ffi'.ioEvents := by
            have hm := holEvaluate'_ioEventsMono mc ffi k ms
              (.halt .resourceLimitHit) mc' ms' ffi' hEval
            simpa only using hm.1
          obtain ⟨io, hioeq⟩ := list_eq_append_of_prefix hpre
          have hioList : io_list = ffi.ioEvents ++ io := by
            rw [← hEvents]
            exact hioeq
          have hEvalW : holEvaluate' mc
              { ffi with oracle := ffi.oracle, ffiState := ffi.ffiState }
              k ms = (.halt .resourceLimitHit, mc', ms', ffi') := hEval
          have htr := (holTracePrefix_machine_halt .outOfMemory
            .resourceLimitHit ffi.oracle ffi.ffiState mc ms io ffi
            (by simp [holHaltRel])).mpr ⟨k, mc', ms', ffi', hEvalW, hioeq⟩
          rcases htr with ⟨n, hn⟩
          exact ⟨n, io, .outOfMemory, hn, hioList, rfl⟩
        · intro h
          rcases h with ⟨n, io, res, htrace, hioList, hres⟩
          have hr : res = .outOfMemory := hres
          rw [hr] at htrace
          have htr := (holTracePrefix_machine_halt .outOfMemory
            .resourceLimitHit ffi.oracle ffi.ffiState mc ms io ffi
            (by simp [holHaltRel])).mp ⟨n, htrace⟩
          rcases htr with ⟨k, mc', ms', ffi', hEvalW, hEvents⟩
          refine ⟨k, mc', ms', ffi', ?_, ?_⟩
          · exact hEvalW
          · exact hEvents.trans hioList.symm
    | ffiOutcome event =>
        rcases event with ⟨ename, econf, ebytes, eout⟩
        have hnot1 : (HolOutcome.ffiOutcome
            { name := ename, configuration := econf, bytes := ebytes,
              outcome := eout }) ≠ .success := by
          intro h
          cases h
        have hnot2 : (HolOutcome.ffiOutcome
            { name := ename, configuration := econf, bytes := ebytes,
              outcome := eout }) ≠ .resourceLimitHit := by
          intro h
          cases h
        simp only [if_neg hnot1, if_neg hnot2]
        constructor
        · intro h
          rcases h with ⟨k, mc', ms', ffi', hEval, hEvents⟩
          have hpre : ffi.ioEvents <+: ffi'.ioEvents := by
            have hm := holEvaluate'_ioEventsMono mc ffi k ms
              (.halt (.ffiOutcome
                { name := ename, configuration := econf, bytes := ebytes,
                  outcome := eout })) mc' ms' ffi' hEval
            simpa only using hm.1
          obtain ⟨io, hioeq⟩ := list_eq_append_of_prefix hpre
          have hioList : io_list = ffi.ioEvents ++ io := by
            rw [← hEvents]
            exact hioeq
          have hEvalW : holEvaluate' mc
              { ffi with oracle := ffi.oracle, ffiState := ffi.ffiState } k ms =
              (.halt (.ffiOutcome
                { name := ename, configuration := econf, bytes := ebytes,
                  outcome := eout }), mc', ms', ffi') := hEval
          have htr := (holTracePrefix_machine_ffiError ffi.oracle
            ffi.ffiState mc ms io ename econf ebytes eout ffi).mpr
            ⟨k, mc', ms', ffi', hEvalW, hioeq⟩
          rcases htr with ⟨n, hn⟩
          refine ⟨n, io, .finalFFI (ename, econf, ebytes) eout, hn,
            hioList, ?_⟩
          exact ⟨ename, econf, ebytes, eout, rfl, rfl⟩
        · intro h
          rcases h with ⟨n, io, res, htrace, hioList, hrest⟩
          rcases hrest with ⟨s, conf, ws, f, hout, hres⟩
          have hevent : (HolFinalEvent.mk ename econf ebytes eout) =
              { name := s, configuration := conf, bytes := ws, outcome := f } := by
            injection hout with heq
          have hres' : res = .finalFFI (s, conf, ws) f := hres
          rw [hres'] at htrace
          rcases (holTracePrefix_machine_ffiError ffi.oracle ffi.ffiState mc ms
              io s conf ws f ffi).mp ⟨n, htrace⟩ with
            ⟨k, mc', ms', ffi', hEvalW, hEvents⟩
          refine ⟨k, mc', ms', ffi', ?_, ?_⟩
          · have hEvalF : holEvaluate' mc ffi k ms =
                (.halt (.ffiOutcome
                  { name := ename, configuration := econf, bytes := ebytes,
                    outcome := eout }), mc', ms', ffi') := by
              rw [← hevent] at hEvalW
              exact hEvalW
            exact hEvalF
          · exact hEvents.trans hioList.symm
  · simp only [machineSemHOL]
    have hA : (∀ k : Nat, ∃ ms' ffi',
        evaluateTargetHOL mc ffi k ms = (.timeOut, ms', ffi')) ↔
        ∀ n : Nat, ∃ io : List HolIoEvent,
          tracePrefix n (ffi.oracle, ffi.ffiState) (holMachineSemItree (mc, ms)) =
            (io, none) := by
      have h1 := holEvaluate'_timeOut_all_iff mc ffi ms
      have h2 : (∀ k : Nat, ∃ (mc' : MachineConfig width state projection)
            (ms' : state) (ffi' : HolFfiState σ),
            holEvaluate' mc
                { ffi with oracle := ffi.oracle, ffiState := ffi.ffiState }
                k ms = (.timeOut, mc', ms', ffi')) ↔
          ∀ k : Nat, ∃ (mc' : MachineConfig width state projection) (ms' : state)
            (ffi' : HolFfiState σ),
            holEvaluate' mc ffi k ms = (.timeOut, mc', ms', ffi') := by
        exact Iff.rfl
      have h3 := holEvaluate'_tracePrefix_diverge (oracle := ffi.oracle)
        (ffiSt := ffi.ffiState) (mc := mc) (ms := ms) (ffi := ffi)
      exact h1.trans (h3.trans h2).symm
    have hSet : (∀ k : Nat, ∃ ms' ffi',
        evaluateTargetHOL mc ffi k ms = (.timeOut, ms', ffi')) →
        (fun ll : HolLList HolIoEvent => ∃ k : Nat,
          HolLList.fromList (evaluateTargetHOL mc ffi k ms).2.2.ioEvents = ll) =
        fun ll : HolLList HolIoEvent => ∃ io : List HolIoEvent,
          (∃ n res, tracePrefix n (ffi.oracle, ffi.ffiState)
            (holMachineSemItree (mc, ms)) = (io, res)) ∧
          HolLList.fromList (ffi.ioEvents ++ io) = ll := by
      intro hAll
      funext ll
      apply propext
      constructor
      · intro hll
        rcases hll with ⟨k, hk⟩
        rcases hAll k with ⟨ms', ffi', hEvalT⟩
        rcases (evaluateTargetHOL_result_iff_holEvaluate' k mc ffi ms
            .timeOut ms' ffi').mp hEvalT with ⟨mc', hEval'⟩
        rcases holEvaluate'_tracePrefix_ioEvents k mc ffi ms mc' ms' ffi' hEval'
          with ⟨n, io, htrace, hEvents⟩
        refine ⟨io, ?_, ?_⟩
        · exact ⟨n, none, htrace⟩
        · rw [← hEvents]
          rw [hEvalT] at hk
          exact hk
      · intro hll
        rcases hll with ⟨io, ⟨⟨n, res, htrace⟩, hll⟩⟩
        cases res with
        | none =>
            rcases holTracePrefix_evaluate'_ioEvents n ffi.oracle ffi
                ffi.ffiState mc ms io htrace with
              ⟨k, mc', ms', ffi', hEval', hEvents⟩
            have hEvalF' : holEvaluate' mc ffi k ms =
                (.timeOut, mc', ms', ffi') := hEval'
            have hEvalT : evaluateTargetHOL mc ffi k ms =
                (.timeOut, ms', ffi') :=
              (evaluateTargetHOL_result_iff_holEvaluate' k mc ffi ms .timeOut
                ms' ffi').mpr ⟨mc', hEvalF'⟩
            refine ⟨k, ?_⟩
            simpa only [hEvalT, hEvents] using hll
        | some r =>
            exfalso
            rcases holTracePrefix_machine_forward n mc ms ffi ffi.oracle
                ffi.ffiState io r htrace with ⟨k, mc', ms', ffi', hEvalW, _⟩
            have hEvalF : holEvaluate' mc ffi k ms =
                (holResultMachine r, mc', ms', ffi') := hEvalW
            rcases hAll k with ⟨msT, ffiT, hEvalT⟩
            rcases (evaluateTargetHOL_result_iff_holEvaluate' k mc ffi ms
                .timeOut msT ffiT).mp hEvalT with ⟨mcT, hEvalTF⟩
            rw [hEvalF] at hEvalTF
            have hfst : holResultMachine r = MachineResult.timeOut :=
              congrArg Prod.fst hEvalTF
            exact (holResultMachine_ne_timeOut r hfst).elim
    constructor
    · intro h
      rcases h with ⟨hP1, hlubE⟩
      have hseteq := hSet hP1
      refine ⟨hA.mp hP1, ?_⟩
      rw [← hseteq]
      exact hlubE
    · intro h
      rcases h with ⟨hA', hlubT⟩
      have hP1 := hA.mpr hA'
      have hseteq := hSet hP1
      refine ⟨hP1, ?_⟩
      rw [hseteq]
      exact hlubT
  · have hfail : machineSemHOL mc ffi ms .fail ↔
        ∃ k : Nat, (evaluateTargetHOL mc ffi k ms).1 = .error := Iff.rfl
    rw [hfail]
    constructor
    · intro h
      rcases h with ⟨k, hk⟩
      rcases hq : evaluateTargetHOL mc ffi k ms with ⟨res, ms', ffi'⟩
      rw [hq] at hk
      have hres : res = .error := hk
      have hEvalT : evaluateTargetHOL mc ffi k ms = (.error, ms', ffi') := by
        rw [hq, hres]
      rcases (evaluateTargetHOL_result_iff_holEvaluate' k mc ffi ms .error
          ms' ffi').mp hEvalT with ⟨mc', hEval'⟩
      have hEvalF : holEvaluate' mc ffi k ms = (.error, mc', ms', ffi') := hEval'
      have hEvalW : holEvaluate' mc
          { ffi with oracle := ffi.oracle, ffiState := ffi.ffiState } k ms =
          (.error, mc', ms', ffi') := hEvalF
      have hpre : ffi.ioEvents <+: ffi'.ioEvents := by
        have hm := holEvaluate'_ioEventsMono mc ffi k ms .error mc' ms' ffi' hEvalF
        simpa only using hm.1
      obtain ⟨io, hioeq⟩ := list_eq_append_of_prefix hpre
      have htr := (holTracePrefix_machine_error ffi.oracle ffi.ffiState mc ms
        io ffi).mpr ⟨k, mc', ms', ffi', hEvalW, hioeq⟩
      rcases htr with ⟨n, hn⟩
      exact ⟨n, io, hn⟩
    · intro h
      rcases h with ⟨n, io, hn⟩
      rcases (holTracePrefix_machine_error ffi.oracle ffi.ffiState mc ms io
          ffi).mp ⟨n, hn⟩ with ⟨k, mc', ms', ffi', hEvalW, _⟩
      have hEvalF : holEvaluate' mc ffi k ms =
          (.error, mc', ms', ffi') := hEvalW
      refine ⟨k, ?_⟩
      have hEvalT : evaluateTargetHOL mc ffi k ms = (.error, ms', ffi') :=
        (evaluateTargetHOL_result_iff_holEvaluate' k mc ffi ms .error
          ms' ffi').mpr ⟨mc', hEvalF⟩
      rw [hEvalT]

end Flapjack
