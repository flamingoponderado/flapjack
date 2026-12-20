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
    proof is longer than 2x the HOL proof because it expands the step cases. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml"
  "evaluate'_add_clock" 198 (words_as_type_indexed_bitvec)]
theorem holEvaluate'_addClock {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (ffi : HolFfiState σ)
    (k : Nat) (ms : state)
    (res : MachineResult × MachineConfig width state projection ×
      state × HolFfiState σ)
    (k' : Nat)
    (h : holEvaluate' mc ffi k ms = res ∧ res.1 ≠ .timeOut) (hle : k ≤ k') :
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
      exact ih mc1 ffi1 ms1 res (k' - 1) h (by omega)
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
  · have hadd := holEvaluate'_addClock mc ffi k1 ms res1 k2 ⟨h1, hnt1⟩ hle
    rw [← h2]
    exact hadd.symm
  · have hadd := holEvaluate'_addClock mc ffi k2 ms res2 k1 ⟨h2, hnt2⟩ hle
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
    (holEvaluate' mc ffi k' ms) k ⟨rfl, hne⟩ hle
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
          ⟨h0, by intro hh; cases hh⟩ with
        ⟨k', hk'le, hk'res, hk'min⟩
      refine ⟨k', le_trans hk'le (Nat.le_succ k), ?_, hk'min⟩
      exact hk'res.trans h.1
    | halt o =>
      rcases ih mc ffi ms (MachineResult.halt o, mc1, ms1, ffi1)
          ⟨h0, by intro hh; cases hh⟩ with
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

end Flapjack
