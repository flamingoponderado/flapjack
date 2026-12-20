module

public import Flapjack.Compiler.Backend.Semantics.TargetSem.Evaluate
public import Flapjack.Misc.DivItree
public import Flapjack.Misc.Option

@[expose] public section

/-!
# `target_itreeSemScript`: an itree semantics for target machine code

Counterpart of
`cakeml/compiler/backend/semantics/target_itreeSemScript.sml`.
-/

namespace Flapjack

open Classical
open Flapjack.Compiler.Encoders.Asm
open Flapjack.Basis.Pure.MlString

/-! ## Target itree result -/

/-- HOL `Datatype: result = Termination | OutOfMemory | Error |
    FinalFFI (ffiname # word8 list # word8 list) ffi_outcome`
    (`target_itreeSemScript.sml:12-17`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeSemScript.sml" "result"]
inductive TargetItreeResult where
  | termination
  | outOfMemory
  | error
  | finalFFI : (HolFfiName × List (BitVec 8) × List (BitVec 8)) →
      HolFfiOutcome → TargetItreeResult

instance : Nonempty TargetItreeResult := ⟨.termination⟩

/-- HOL's inline event tuple `ffiname # word8 list # word8 list`; this
    abbreviation is Flapjack infrastructure. -/
abbrev TargetItreeEvent :=
  HolFfiName × List (BitVec 8) × List (BitVec 8)

/-- HOL `eval_to_def` (`target_itreeSemScript.sml:19-107`): clocked target
    machine behaviour as a Div-carrying itree step function. -/
@[hol "cakeml/compiler/backend/semantics/target_itreeSemScript.sml"
  "eval_to_def" 19 (words_as_type_indexed_bitvec)]
noncomputable def holEvalTo {width : Nat} [NeZero width]
    {state projection : Type} :
    Nat → MachineConfig width state projection → state →
      HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
        (MachineConfig width state projection × state)
  | 0, _, _ => .div
  | k + 1, mc, ms =>
      let pc := mc.target.getPc ms
      if mc.progAddresses pc ∧ pc ∉ mc.ffiEntryPcs then
        if encodedBytesInMemHOL mc.target.config pc (mc.target.getByte ms)
            mc.progAddresses then
          let ms1 := mc.target.next ms
          let (ms2, newOracle) := applyOracleHOL mc.nextInterfer ms1
          let mc' := { mc with nextInterfer := newOracle }
          if mc'.target.stateOk ms = true ∧ mc'.target.stateOk ms1 = true ∧
              mc'.target.stateOk ms2 = true ∧
              (∀ x, ¬ mc'.progAddresses x →
                mc'.target.getByte ms1 x = mc'.target.getByte ms x) then
            holEvalTo k mc' ms2
          else .ret .error
        else .ret .error
      else if pc = mc.haltPc then
        if mc.target.getReg ms mc.ptrReg = 0 then .ret .termination
        else .ret .outOfMemory
      else if pc = mc.ccachePc then
        let (ms1, newOracle) := applyOracleHOL mc.ccacheInterfer
          (mc.target.getReg ms mc.ptrReg, mc.target.getReg ms mc.lenReg, ms)
        holEvalTo k { mc with ccacheInterfer := newOracle } ms1
      else
        match Misc.findIndex pc mc.ffiEntryPcs 0 with
        | none => .ret .error
        | some ffiIndex =>
          let name := holEl ffiIndex mc.ffiNames
          match name with
          | .sharedMem op =>
            match sptAListLookup ffiIndex mc.mmioInfo with
            | none => .ret .error
            | some (nb, address, reg, pc') =>
              match address with
              | .addr r off =>
                let ad := mc.target.getReg ms r + off
                match op with
                | .mappedRead =>
                  if (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
                      mc.sharedAddresses ad ∧
                      isValidMappedRead pc nb address reg pc' mc.target ms
                        mc.progAddresses then
                    let mc1 :=
                      { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
                    .vis (.sharedMem .mappedRead, [nb],
                        HolByte.wordToBytes ad false)
                      (fun newBytes : List (BitVec 8) =>
                        (mc1, mc.ffiInterfer 0 (ffiIndex, newBytes, ms)))
                  else .ret .error
                | .mappedWrite =>
                  if (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
                      mc.sharedAddresses ad ∧
                      isValidMappedWrite pc nb address reg pc' mc.target ms
                        mc.progAddresses then
                    let w := mc.target.getReg ms reg
                    let bytes :=
                      (if nb = 0 then HolByte.wordToBytes w false
                        else HolByte.wordToBytesAux nb.toNat w false) ++
                      HolByte.wordToBytes ad false
                    let mc1 :=
                      { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
                    .vis (.sharedMem .mappedWrite, [nb], bytes)
                      (fun newBytes : List (BitVec 8) =>
                        (mc1, mc.ffiInterfer 0 (ffiIndex, newBytes, ms)))
                  else .ret .error
          | .extCall _ =>
            match sptAListLookup ffiIndex mc.mmioInfo with
            | some _ => .ret .error
            | none =>
              match readFfiBytearraysHOL mc ms with
              | (some bytes, some bytes2) =>
                let mc1 :=
                  { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
                if name = HolFfiName.extCall (MlString.implode []) then
                  holEvalTo k mc1
                    (mc.ffiInterfer 0 (ffiIndex, bytes2, ms))
                else
                  .vis (name, bytes, bytes2)
                    (fun newBytes : List (BitVec 8) =>
                      (mc1, mc.ffiInterfer 0 (ffiIndex, newBytes, ms)))
              | _ => .ret .error

/-- HOL `eval_def` (`target_itreeSemScript.sml:110-115`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeSemScript.sml"
  "eval_def" 110 (words_as_type_indexed_bitvec)]
noncomputable def holEval {width : Nat} [NeZero width]
    {state projection : Type}
    (p : MachineConfig width state projection × state) :
    HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
      (MachineConfig width state projection × state) :=
  match holOptionSome
      (fun k : Nat => holEvalTo k p.1 p.2 ≠ .div) with
  | none => .div
  | some k => holEvalTo k p.1 p.2

/-- HOL `machine_sem_itree_def` (`target_itreeSemScript.sml:117-122`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreeSemScript.sml"
  "machine_sem_itree_def" 117 (words_as_type_indexed_bitvec)]
noncomputable def holMachineSemItree {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state) :
    HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) TargetItreeEvent
      TargetItreeResult :=
  holDivUnfoldErr holEval
    ((fun (_, _, ws) (r : List (BitVec 8)) => ws.length = r.length),
      TargetItreeResult.finalFFI,
      fun e => TargetItreeResult.finalFFI e .failed)
    (mc, ms)

end Flapjack
