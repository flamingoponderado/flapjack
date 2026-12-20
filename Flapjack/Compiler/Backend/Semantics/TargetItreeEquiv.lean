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

end Flapjack
