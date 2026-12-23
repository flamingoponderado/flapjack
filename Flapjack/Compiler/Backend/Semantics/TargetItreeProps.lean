module

public import Flapjack.Compiler.Backend.Semantics.TargetItreeSem
public import Flapjack.AltSemantics.ItreeSemanticsProps
public import Flapjack.Misc.FindIndex
public import Flapjack.Misc.ListEl
public import Flapjack.Misc.Sptree
public import Flapjack.Byte

@[expose] public section

/-!
# `target_itreePropsScript`: properties of the itree target semantics

Counterpart of `cakeml/compiler/backend/semantics/target_itreePropsScript.sml`.
-/

namespace Flapjack

open Classical
open Flapjack.Compiler.Encoders.Asm
open Flapjack.Basis.Pure.MlString
open Flapjack.AltSemantics

/-- HOL `eval_to'_def` (`target_itreePropsScript.sml:70-161`): `eval_to`
    paired with its final machine configuration and state. -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_def" 70 (words_as_type_indexed_bitvec)]
noncomputable def holEvalTo' {width : Nat} [NeZero width]
    {state projection : Type} :
    Nat → MachineConfig width state projection → state →
      HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
        (MachineConfig width state projection × state) ×
      MachineConfig width state projection × state
  | 0, mc, ms => (.div, mc, ms)
  | k + 1, mc, ms =>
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
            holEvalTo' k mc' ms2
          else (.ret .error, mc', ms)
        else (.ret .error, mc, ms)
      else if pc = mc.haltPc then
        if mc.target.getReg ms mc.ptrReg = 0 then
          (.ret .termination, mc, ms)
        else (.ret .outOfMemory, mc, ms)
      else if pc = mc.ccachePc then
        let (ms1, newOracle) := applyOracleHOL mc.ccacheInterfer
          (mc.target.getReg ms mc.ptrReg, mc.target.getReg ms mc.lenReg, ms)
        holEvalTo' k { mc with ccacheInterfer := newOracle } ms1
      else
        match Misc.findIndex pc mc.ffiEntryPcs 0 with
        | none => (.ret .error, mc, ms)
        | some ffiIndex =>
          let name := holEl ffiIndex mc.ffiNames
          match name with
          | .sharedMem op =>
            match sptAListLookup ffiIndex mc.mmioInfo with
            | none => (.ret .error, mc, ms)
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
                    (.vis (.sharedMem .mappedRead, [nb],
                        HolByte.wordToBytes ad false)
                      (fun newBytes : List (BitVec 8) =>
                        (mc1, mc.ffiInterfer 0 (ffiIndex, newBytes, ms))),
                      mc1, ms)
                  else (.ret .error, mc, ms)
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
                    (.vis (.sharedMem .mappedWrite, [nb], bytes)
                      (fun newBytes : List (BitVec 8) =>
                        (mc1, mc.ffiInterfer 0 (ffiIndex, newBytes, ms))),
                      mc1, ms)
                  else (.ret .error, mc, ms)
          | .extCall _ =>
            match sptAListLookup ffiIndex mc.mmioInfo with
            | some _ => (.ret .error, mc, ms)
            | none =>
              match readFfiBytearraysHOL mc ms with
              | (some bytes, some bytes2) =>
                let mc1 :=
                  { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
                if name = HolFfiName.extCall (MlString.implode []) then
                  holEvalTo' k mc1
                    (mc.ffiInterfer 0 (ffiIndex, bytes2, ms))
                else
                  (.vis (name, bytes, bytes2)
                    (fun newBytes : List (BitVec 8) =>
                      (mc1, mc.ffiInterfer 0 (ffiIndex, newBytes, ms))),
                    mc1, ms)
              | _ => (.ret .error, mc, ms)

/-- HOL `eval_to'_0` (`target_itreePropsScript.sml:163-167`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_0" 163 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_zero {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state) :
    holEvalTo' 0 mc ms = (.div, mc, ms) := rfl

/-- HOL `eval_to_eval_to'` (`target_itreePropsScript.sml:169-178`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to_eval_to'" 169 (words_as_type_indexed_bitvec)]
theorem holEvalTo_evalTo' {width : Nat} [NeZero width]
    {state projection : Type} (k : Nat)
    (mc : MachineConfig width state projection) (ms : state) :
    holEvalTo k mc ms = (holEvalTo' k mc ms).1 := by
  induction k generalizing mc ms with
  | zero => rfl
  | succ k ih =>
      simp only [holEvalTo, holEvalTo', ih]
      split_ifs
      all_goals try rfl
      all_goals
        cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
        | none => simp only [hfind] at *
        | some ffiIndex =>
          simp only [hfind] at *
          cases hname : holEl ffiIndex mc.ffiNames with
          | sharedMem op =>
              simp only [hname] at *
              cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
              | none => simp only [hlook] at *
              | some info =>
                  simp only [hlook] at *
                  rcases info with ⟨nb, address, reg, pc'⟩
                  cases address with
                  | addr r off =>
                      cases op with
                      | mappedRead =>
                          split_ifs
                          all_goals try rfl
                      | mappedWrite =>
                          split_ifs
                          all_goals try rfl
          | extCall name =>
              simp only [hname] at *
              cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
              | some _ => simp only [hlook] at *
              | none =>
                  simp only [hlook] at *
                  cases hread : readFfiBytearraysHOL mc ms with
                  | mk b1 b2 =>
                      simp only [hread] at *
                      cases b1 with
                      | none => rfl
                      | some bytes =>
                          cases b2 with
                          | none => rfl
                          | some bytes2 =>
                              split_ifs
                              all_goals try rfl

/-- HOL `eval_to'_step` (`target_itreePropsScript.sml:180-191`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_step" 180 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_step {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state) (n : Nat) :
    holEvalTo' 0 mc ms = (.div, mc, ms) ∧
    holEvalTo' (n + 1) mc ms =
      match holEvalTo' 1 mc ms with
      | (.ret v, mc', ms') => (.ret v, mc', ms')
      | (.div, mc', ms') => holEvalTo' n mc' ms'
      | (.vis e f, mc', ms') => (.vis e f, mc', ms') := by
  constructor
  · rfl
  · simp only [holEvalTo']
    split_ifs
    all_goals try rfl
    all_goals
      cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
      | none => simp only [hfind] at *
      | some ffiIndex =>
        simp only [hfind] at *
        cases hname : holEl ffiIndex mc.ffiNames with
        | sharedMem op =>
            simp only [hname] at *
            cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
            | none => simp only [hlook] at *
            | some info =>
                simp only [hlook] at *
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                    cases op with
                    | mappedRead =>
                        split_ifs
                        all_goals try rfl
                    | mappedWrite =>
                        split_ifs
                        all_goals try rfl
        | extCall name =>
            simp only [hname] at *
            cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
            | some _ => simp only [hlook] at *
            | none =>
                simp only [hlook] at *
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                    simp only [hread] at *
                    cases b1 with
                    | none => rfl
                    | some bytes =>
                        cases b2 with
                        | none => rfl
                        | some bytes2 =>
                            split_ifs
                            all_goals try rfl

/-- HOL `eval_to'_step_alt` (`target_itreePropsScript.sml:193-205`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_step_alt" 193 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_step_alt {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state) (n : Nat) :
    holEvalTo' 0 mc ms = (.div, mc, ms) ∧
    holEvalTo' (n + 1) mc ms =
      match holEvalTo' n mc ms with
      | (.ret v, mc', ms') => (.ret v, mc', ms')
      | (.div, mc', ms') => holEvalTo' 1 mc' ms'
      | (.vis e f, mc', ms') => (.vis e f, mc', ms') := by
  constructor
  · rfl
  · induction n generalizing mc ms with
    | zero =>
        simp only [holEvalTo']
    | succ n ih =>
        rw [(holEvalTo'_step mc ms (n + 1)).2]
        rcases h1 : holEvalTo' 1 mc ms with ⟨tree, mc1, ms1⟩
        rw [(holEvalTo'_step mc ms n).2]
        simp only [h1]
        cases tree with
        | ret v => rfl
        | vis e f => rfl
        | div => exact ih mc1 ms1

/-- HOL `eval_to'_add` (`target_itreePropsScript.sml:207-217`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_add" 207 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_add {width : Nat} [NeZero width]
    {state projection : Type} (a b : Nat)
    (mc : MachineConfig width state projection) (ms : state) :
    holEvalTo' (a + b) mc ms =
      match holEvalTo' b mc ms with
      | (.ret v, mc', ms') => (.ret v, mc', ms')
      | (.div, mc', ms') => holEvalTo' a mc' ms'
      | (.vis e f, mc', ms') => (.vis e f, mc', ms') := by
  induction a generalizing mc ms with
  | zero =>
      simp only [Nat.zero_add]
      rcases hb : holEvalTo' b mc ms with ⟨tree, mc', ms'⟩
      cases tree with
      | ret v => rfl
      | vis e f => rfl
      | div => rfl
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      rw [(holEvalTo'_step_alt mc ms (a + b)).2]
      rw [ih mc ms]
      rcases hb : holEvalTo' b mc ms with ⟨tree, mc', ms'⟩
      cases tree with
      | ret v => rfl
      | vis e f => rfl
      | div =>
          dsimp only
          rw [(holEvalTo'_step_alt mc' ms' a).2]

/-- HOL `eval_to'_add_alt` (`target_itreePropsScript.sml:219-227`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_add_alt" 219 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_add_alt {width : Nat} [NeZero width]
    {state projection : Type} (a b : Nat)
    (mc : MachineConfig width state projection) (ms : state) :
    holEvalTo' (a + b) mc ms =
      match holEvalTo' a mc ms with
      | (.ret v, mc', ms') => (.ret v, mc', ms')
      | (.div, mc', ms') => holEvalTo' b mc' ms'
      | (.vis e f, mc', ms') => (.vis e f, mc', ms') := by
  rw [Nat.add_comm a b]
  exact holEvalTo'_add b a mc ms


/-- HOL `machine_sem_itree`
    (`target_itreePropsScript.sml:14-24`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "machine_sem_itree" 13 (words_as_type_indexed_bitvec)]
theorem holMachineSemItree_expand {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state) :
    holMachineSemItree (mc, ms) =
      match holEval (mc, ms) with
      | .ret r => holDivTreeRet r
      | .div => holDivDiv
      | .vis (s, ws1, ws2) f =>
          holDivVis (s, ws1, ws2) (fun a =>
            match a with
            | .inl x =>
                holDivTreeRet (TargetItreeResult.finalFFI (s, ws1, ws2) x)
            | .inr y =>
                if ws2.length = y.length then holMachineSemItree (f y)
                else holDivTreeRet
                  (TargetItreeResult.finalFFI (s, ws1, ws2) .failed)) := by
  unfold holMachineSemItree
  rw [holDivUnfoldErr_eq]
  cases holEval (mc, ms) with
  | ret r => rfl
  | div => rfl
  | vis e g =>
      rcases e with ⟨s, ws1, ws2⟩
      rw [holDivVis_inj]
      refine ⟨rfl, funext fun a => ?_⟩
      cases a with
      | inl x => rfl
      | inr y => simp only [decide_eq_true_eq]

/-- HOL `machine_sem_itree_eq`
    (`target_itreePropsScript.sml:49-54`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "machine_sem_itree_eq" 60 (words_as_type_indexed_bitvec)]
theorem holMachineSemItree_eq {width : Nat} [NeZero width]
    {state projection : Type}
    (mc mc' : MachineConfig width state projection) (ms ms' : state)
    (h : holEval (mc, ms) = holEval (mc', ms')) :
    holMachineSemItree (mc, ms) = holMachineSemItree (mc', ms') := by
  rw [holMachineSemItree_expand, holMachineSemItree_expand, h]

/-- HOL `Sh_not_Ext` (`target_itreePropsScript.sml:323-326`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "Sh_not_Ext" 295]
theorem holSh_not_Ext (x : HolFfiName) :
    (∃ s : HolShmemOp, x = HolFfiName.sharedMem s) ↔
      (∀ s : MlString, x ≠ HolFfiName.extCall s) := by
  cases x with
  | sharedMem s => simp
  | extCall s => simp

/-- HOL `not_Sh_Ext` (`target_itreePropsScript.sml:329-332`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "not_Sh_Ext" 301]
theorem holNot_Sh_Ext (x : HolFfiName) :
    (∀ s : HolShmemOp, x ≠ HolFfiName.sharedMem s) ↔
      (∃ s : MlString, x = HolFfiName.extCall s) := by
  cases x with
  | sharedMem s => simp
  | extCall s => simp

/-- HOL `eval_to'_add_clock`
    (`target_itreePropsScript.sml:229-235`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_add_clock" 229 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_add_clock {width : Nat} [NeZero width]
    {state projection : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ms : state)
    (res : HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
        (MachineConfig width state projection × state) ×
      MachineConfig width state projection × state)
    (k' : Nat)
    (h : holEvalTo' k mc ms = res ∧ res.1 ≠ .div ∧ k ≤ k') :
    holEvalTo' k' mc ms = res := by
  rcases h with ⟨hres, hndiv, hle⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm k d]
  rw [holEvalTo'_add d k mc ms, hres]
  rcases res with ⟨tree, mc', ms'⟩
  cases tree with
  | ret v => rfl
  | vis e f => rfl
  | div => exact absurd rfl hndiv

/-- HOL `eval_to'_agree` (`target_itreePropsScript.sml:238-245`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_agree" 240 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_agree {width : Nat} [NeZero width]
    {state projection : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ms : state)
    (res1 : HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
        (MachineConfig width state projection × state) ×
      MachineConfig width state projection × state)
    (res2 : HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
        (MachineConfig width state projection × state) ×
      MachineConfig width state projection × state)
    (k' : Nat)
    (h : holEvalTo' k mc ms = res1 ∧ holEvalTo' k' mc ms = res2 ∧
      res1.1 ≠ .div ∧ res2.1 ≠ .div) :
    res1 = res2 := by
  rcases h with ⟨h1, h2, hndiv1, hndiv2⟩
  rcases le_total k k' with hle | hle
  · have hk := holEvalTo'_add_clock k mc ms res1 k' ⟨h1, hndiv1, hle⟩
    rw [hk] at h2
    exact h2
  · have hk := holEvalTo'_add_clock k' mc ms res2 k ⟨h2, hndiv2, hle⟩
    rw [hk] at h1
    exact h1.symm

/-- HOL `eval_to'_remove_clock`
    (`target_itreePropsScript.sml:248-253`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_remove_clock" 253 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_remove_clock {width : Nat} [NeZero width]
    {state projection : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ms : state)
    (res : HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
        (MachineConfig width state projection × state) ×
      MachineConfig width state projection × state)
    (k' : Nat)
    (h : holEvalTo' k mc ms = res ∧ res.1 = .div ∧ k' ≤ k) :
    (holEvalTo' k' mc ms).1 = .div := by
  rcases h with ⟨hres, hdiv, hle⟩
  by_contra hne
  have hk := holEvalTo'_add_clock k' mc ms (holEvalTo' k' mc ms) k
    ⟨rfl, hne, hle⟩
  rw [hres] at hk
  have hfst : res.1 = (holEvalTo' k' mc ms).1 := congrArg Prod.fst hk
  rw [hdiv] at hfst
  exact hne hfst.symm


private theorem holEvalTo'_one_not_finalFFI
    {width : Nat} [NeZero width] {state projection : Type}
    (p : TargetItreeEvent) (out : HolFfiOutcome)
    (mc : MachineConfig width state projection) (ms : state)
    (mc' : MachineConfig width state projection) (ms' : state) :
    holEvalTo' 1 mc ms ≠
      (.ret (TargetItreeResult.finalFFI p out), mc', ms') := by
  intro h
  simp only [holEvalTo'] at h
  split_ifs at h
  all_goals try cases h
  all_goals try simp at h
  cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
  | none =>
      simp only [hfind] at h
      cases h
  | some ffiIndex =>
      simp only [hfind] at h
      cases hname : holEl ffiIndex mc.ffiNames with
      | sharedMem op =>
          simp only [hname] at h
          cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
          | none =>
              simp only [hlook] at h
              cases h
          | some info =>
              simp only [hlook] at h
              rcases info with ⟨nb, address, reg, pc'⟩
              cases address with
              | addr r off =>
                  cases op with
                  | mappedRead =>
                      split_ifs at h
                      all_goals cases h
                  | mappedWrite =>
                      split_ifs at h
                      all_goals cases h
      | extCall name =>
          simp only [hname] at h
          cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
          | some _ =>
              simp only [hlook] at h
              cases h
          | none =>
              simp only [hlook] at h
              cases hread : readFfiBytearraysHOL mc ms with
              | mk b1 b2 =>
                  simp only [hread] at h
                  cases b1 with
                  | none => cases h
                  | some bytes =>
                      cases b2 with
                      | none => cases h
                      | some bytes2 =>
                          split_ifs at h
                          all_goals cases h


/-- HOL `eval_to'_min` (`target_itreePropsScript.sml:260-284`). HOL's vacuous
    `ffi` binder is retained as `_ffi`. -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_min" 260 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_min {width : Nat} [NeZero width]
    {state projection : Type} {δ : Type}
    (k : Nat) (mc : MachineConfig width state projection) (_ffi : δ)
    (ms : state)
    (res : HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
        (MachineConfig width state projection × state) ×
      MachineConfig width state projection × state)
    (h : holEvalTo' k mc ms = res ∧ res.1 ≠ .div) :
    ∃ k', k' ≤ k ∧ holEvalTo' k' mc ms = res ∧
      ∀ m, m < k' → ∃ mc' ms', holEvalTo' m mc ms = (.div, mc', ms') := by
  induction k generalizing mc ms with
  | zero =>
      rcases h with ⟨hres, hndiv⟩
      rw [holEvalTo'_zero] at hres
      rw [← hres] at hndiv
      exact absurd rfl hndiv
  | succ k ih =>
      rcases h with ⟨hres, hndiv⟩
      rw [(holEvalTo'_step_alt mc ms k).2] at hres
      rcases hk : holEvalTo' k mc ms with ⟨tree, mc1, ms1⟩
      rw [hk] at hres
      cases tree with
      | ret v =>
          dsimp only at hres
          have hkres : holEvalTo' k mc ms = res := by
            rw [hk]
            exact hres
          have hresndiv : res.1 ≠ .div := hndiv
          rcases ih mc ms ⟨hkres, hresndiv⟩ with ⟨k0, hle, hk0, hmin⟩
          exact ⟨k0, Nat.le_succ_of_le hle, hk0, hmin⟩
      | vis e f =>
          dsimp only at hres
          have hkres : holEvalTo' k mc ms = res := by
            rw [hk]
            exact hres
          have hresndiv : res.1 ≠ .div := hndiv
          rcases ih mc ms ⟨hkres, hresndiv⟩ with ⟨k0, hle, hk0, hmin⟩
          exact ⟨k0, Nat.le_succ_of_le hle, hk0, hmin⟩
      | div =>
          dsimp only at hres
          refine ⟨k + 1, le_refl _, ?_, ?_⟩
          · rw [(holEvalTo'_step_alt mc ms k).2, hk]
            dsimp only
            exact hres
          · intro m hm
            have hle : m ≤ k := Nat.le_of_lt_succ hm
            have hdiv := holEvalTo'_remove_clock k mc ms (.div, mc1, ms1) m
              ⟨hk, rfl, hle⟩
            rcases hmres : holEvalTo' m mc ms with ⟨t, mc', ms'⟩
            rw [hmres] at hdiv
            simp only at hdiv
            exact ⟨mc', ms', by rw [hdiv]⟩

/-- HOL `eval_to'_Ret_FinalFFI`
    (`target_itreePropsScript.sml:286-293`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_Ret_FinalFFI" 286 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_Ret_FinalFFI {width : Nat} [NeZero width]
    {state projection : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ms : state)
    (p : TargetItreeEvent) (out : HolFfiOutcome)
    (mc' : MachineConfig width state projection) (ms' : state) :
    holEvalTo' k mc ms ≠
      (.ret (TargetItreeResult.finalFFI p out), mc', ms') := by
  induction k generalizing mc ms with
  | zero =>
      intro h
      simp only [holEvalTo'_zero] at h
      cases h
  | succ k ih =>
      intro h
      rw [(holEvalTo'_step mc ms k).2] at h
      rcases h1 : holEvalTo' 1 mc ms with ⟨tree, mc1, ms1⟩
      rw [h1] at h
      cases tree with
      | ret r =>
          dsimp only at h
          injection h with htree _
          injection htree with hret
          apply holEvalTo'_one_not_finalFFI p out mc ms mc1 ms1
          rw [h1, hret]
      | div =>
          dsimp only at h
          exact ih mc1 ms1 h
      | vis e f =>
          dsimp only at h
          cases h


/-- HOL `eval_to'_1_Vis` (`target_itreePropsScript.sml:307-351`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_to'_1_Vis" 307 (words_as_type_indexed_bitvec)]
theorem holEvalTo'_one_vis {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : List (BitVec 8) → MachineConfig width state projection × state)
    (mc' : MachineConfig width state projection) (ms' : state) :
    holEvalTo' 1 mc ms = (.vis (s, conf, ws) f, mc', ms') ↔
      (¬ (mc.progAddresses (mc.target.getPc ms) ∧
            mc.target.getPc ms ∉ mc.ffiEntryPcs)) ∧
      mc.target.getPc ms ≠ mc.haltPc ∧
      mc.target.getPc ms ≠ mc.ccachePc ∧
      (∃ n : Nat,
        Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 = some n ∧
        ((s = .sharedMem .mappedRead ∧
          ∃ (nb : BitVec 8) (ad : BitVec width) (r : Nat)
            (off : BitVec width) (reg : Nat) (pc' : BitVec width),
            sptAListLookup n mc.mmioInfo = some (nb, .addr r off, reg, pc') ∧
            ad = mc.target.getReg ms r + off ∧
            (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
            mc.sharedAddresses ad ∧
            isValidMappedRead (mc.target.getPc ms) nb (.addr r off) reg pc'
              mc.target ms mc.progAddresses ∧
            conf = [nb] ∧
            ws = HolByte.wordToBytes ad false) ∨
        (s = .sharedMem .mappedWrite ∧
          ∃ (nb : BitVec 8) (ad : BitVec width) (r : Nat)
            (off : BitVec width) (reg : Nat) (pc' : BitVec width),
            sptAListLookup n mc.mmioInfo = some (nb, .addr r off, reg, pc') ∧
            ad = mc.target.getReg ms r + off ∧
            (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
            mc.sharedAddresses ad ∧
            isValidMappedWrite (mc.target.getPc ms) nb (.addr r off) reg pc'
              mc.target ms mc.progAddresses ∧
            conf = [nb] ∧
            ws = (if nb = 0 then HolByte.wordToBytes (mc.target.getReg ms reg) false
                  else HolByte.wordToBytesAux nb.toNat (mc.target.getReg ms reg) false) ++
              HolByte.wordToBytes ad false) ∨
        ∃ t : MlString, s = .extCall t ∧
          sptAListLookup n mc.mmioInfo = none ∧
          readFfiBytearraysHOL mc ms = (some conf, some ws)) ∧
        s ≠ HolFfiName.extCall (MlString.implode []) ∧
        s = holEl n mc.ffiNames ∧
        mc' = { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer } ∧
        ms' = ms ∧
        f = fun newBytes => (mc', mc.ffiInterfer 0 (n, newBytes, ms))) := by
  constructor
  · intro h
    simp only [holEvalTo'] at h
    split_ifs at h
    all_goals try cases h
    have hnotprog : ¬ (mc.progAddresses (mc.target.getPc ms) ∧
        mc.target.getPc ms ∉ mc.ffiEntryPcs) := by
      assumption
    have hhalt : ¬ mc.target.getPc ms = mc.haltPc := by
      assumption
    have hccache : ¬ mc.target.getPc ms = mc.ccachePc := by
      assumption
    cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
    | none =>
        simp only [hfind] at h
        cases h
    | some n =>
        simp only [hfind] at h
        cases hname : holEl n mc.ffiNames with
        | sharedMem op =>
            simp only [hname] at h
            cases hlook : sptAListLookup n mc.mmioInfo with
            | none =>
                simp only [hlook] at h
                cases h
            | some info =>
                simp only [hlook] at h
                rcases info with ⟨nb, address, reg, pc'⟩
                cases address with
                | addr r off =>
                    cases op with
                    | mappedRead =>
                        dsimp only at h
                        by_cases hguard :
                            (if nb = 0 then
                              (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                            else True) ∧
                            mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                            isValidMappedRead (mc.target.getPc ms) nb (.addr r off)
                              reg pc' mc.target ms mc.progAddresses
                        · rw [ite_eq_left hguard] at h
                          injection h with htree htail
                          injection htree with hevent hcont
                          injection hevent with hsL hrestEv
                          injection hrestEv with hconfL hwsL
                          injection htail with hmc1 hms
                          refine ⟨hnotprog, hhalt, hccache, n, rfl, ?_, ?_,
                            ?_, ?_, ?_, ?_⟩
                          · left
                            refine ⟨hsL.symm, nb, mc.target.getReg ms r + off,
                              r, off, reg, pc', hlook, rfl, hguard.1,
                              hguard.2.1, hguard.2.2, hconfL.symm, hwsL.symm⟩
                          · intro heq
                            cases hsL.trans heq
                          · exact hsL.symm.trans hname.symm
                          · exact hmc1.symm
                          · exact hms.symm
                          · rw [← hmc1]
                            exact hcont.symm
                        · rw [ite_eq_right hguard] at h
                          cases h
                    | mappedWrite =>
                        dsimp only at h
                        by_cases hguard :
                            (if nb = 0 then
                              (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                            else True) ∧
                            mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                            isValidMappedWrite (mc.target.getPc ms) nb (.addr r off)
                              reg pc' mc.target ms mc.progAddresses
                        · rw [ite_eq_left hguard] at h
                          injection h with htree htail
                          injection htree with hevent hcont
                          injection hevent with hsL hrestEv
                          injection hrestEv with hconfL hwsL
                          injection htail with hmc1 hms
                          refine ⟨hnotprog, hhalt, hccache, n, rfl, ?_, ?_,
                            ?_, ?_, ?_, ?_⟩
                          · right
                            left
                            refine ⟨hsL.symm, nb, mc.target.getReg ms r + off,
                              r, off, reg, pc', hlook, rfl, hguard.1,
                              hguard.2.1, hguard.2.2, hconfL.symm, hwsL.symm⟩
                          · intro heq
                            cases hsL.trans heq
                          · exact hsL.symm.trans hname.symm
                          · exact hmc1.symm
                          · exact hms.symm
                          · rw [← hmc1]
                            exact hcont.symm
                        · rw [ite_eq_right hguard] at h
                          cases h
        | extCall callName =>
            simp only [hname] at h
            cases hlook : sptAListLookup n mc.mmioInfo with
            | some _ =>
                simp only [hlook] at h
                cases h
            | none =>
                simp only [hlook] at h
                cases hread : readFfiBytearraysHOL mc ms with
                | mk b1 b2 =>
                    simp only [hread] at h
                    cases b1 with
                    | none => cases h
                    | some bytes =>
                        cases b2 with
                        | none => cases h
                        | some bytes2 =>
                            dsimp only at h
                            by_cases hguard :
                                HolFfiName.extCall callName =
                                  HolFfiName.extCall (MlString.implode [])
                            · rw [ite_eq_left hguard] at h
                              cases h
                            · rw [ite_eq_right hguard] at h
                              injection h with htree htail
                              injection htree with hevent hcont
                              injection hevent with hsL hrestEv
                              injection hrestEv with hconfL hwsL
                              injection htail with hmc1 hms
                              refine ⟨hnotprog, hhalt, hccache, n, rfl, ?_, ?_,
                                ?_, ?_, ?_, ?_⟩
                              · right
                                right
                                refine ⟨callName, hsL.symm, hlook, ?_⟩
                                simp [hconfL, hwsL]
                              · intro heq
                                exact hguard (hsL.trans heq)
                              · exact hsL.symm.trans hname.symm
                              · exact hmc1.symm
                              · exact hms.symm
                              · rw [← hmc1]
                                exact hcont.symm
  · rintro ⟨hnotprog, hhalt, hccache, hrest⟩
    rcases hrest with ⟨n, hfind, hrest⟩
    rcases hrest with ⟨hcases, hne, hname, hmc, hms, hf⟩
    simp only [holEvalTo']
    rw [ite_eq_right hnotprog, ite_eq_right hhalt, ite_eq_right hccache]
    rw [hfind]
    dsimp only
    rw [← hname]
    rcases hcases with
      ⟨hs, nb, ad, r, off, reg, pc', hlook, had, hcond, hshared, hvalid,
        hconf, hws⟩ |
      ⟨hs, nb, ad, r, off, reg, pc', hlook, had, hcond, hshared, hvalid,
        hconf, hws⟩ |
      ⟨t, hs, hlook, hread⟩
    · rw [hs]
      dsimp only
      rw [hlook]
      dsimp only
      rw [← had]
      rw [ite_eq_left ⟨hcond, hshared, hvalid⟩]
      rw [hf, hmc, hms, hconf, hws]
    · rw [hs]
      dsimp only
      rw [hlook]
      dsimp only
      rw [← had]
      rw [ite_eq_left ⟨hcond, hshared, hvalid⟩]
      rw [hf, hmc, hms, hconf, hws]
    · rw [hs]
      dsimp only
      rw [hlook]
      dsimp only
      rw [hread]
      dsimp only
      have hne' : HolFfiName.extCall t ≠
          HolFfiName.extCall (MlString.implode []) := by
        intro heq
        exact hne (hs.trans heq)
      rw [ite_eq_right hne']
      rw [hf, hmc, hms]


private theorem targetHolDivTail_vis {α ε ρ : Type} [Nonempty ρ] (e : ε)
    (g : α → HolDivItree α ε ρ) (a : α) :
    holDivTail (holDivVis e g) a e (holDivVis_rep_nil e g) = g a := by
  apply holDivItree_ext_rep
  funext p
  simp [holDivTail, holDivVis_rep_cons]

private theorem targetTracePrefix_succ_ret {α β : Type} [Nonempty α]
    (n : Nat) (oracle : HolOracle β) (ffi : β) (r : α) :
    tracePrefix (n + 1) (oracle, ffi)
      (holDivTreeRet (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := AltSemantics.FfiEvent) (ρ := α) r) = ([], some r) := by
  unfold tracePrefix
  simp [holDivRet_rep_nil]

private theorem targetTracePrefix_succ_div {α β : Type} [Nonempty α]
    (n : Nat) (oracle : HolOracle β) (ffi : β) :
    tracePrefix (n + 1) (oracle, ffi)
      (holDivDiv (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := AltSemantics.FfiEvent) (ρ := α)) = ([], none) := by
  unfold tracePrefix
  simp [holDivDiv_rep_nil]

private theorem targetTracePrefix_succ_vis {α β : Type} [Nonempty α]
    (n : Nat) (oracle : HolOracle β) (ffi : β)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent α) :
    tracePrefix (n + 1) (oracle, ffi)
      (holDivVis (α := HolFfiOutcome ⊕ List (BitVec 8)) (ε := AltSemantics.FfiEvent)
        (ρ := α) (s, conf, ws) f) =
      match oracle s ffi conf ws with
      | .ret ffiSt' ws' =>
          let (io, res) := tracePrefix n (oracle, ffiSt') (f (.inr ws'))
          if ws.length ≠ ws'.length then (io, res)
          else ({ name := s, configuration := conf,
                  bytes := ws.zip ws' } :: io, res)
      | .final outcome =>
          tracePrefix n (oracle, ffi) (f (.inl outcome)) := by
  conv_lhs => unfold tracePrefix
  simp [targetHolDivTail_vis]
  rfl

/-- HOL `trace_prefix_machine_sem_itree`
    (`target_itreePropsScript.sml:32-47`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "trace_prefix_machine_sem_itree" 32 (words_as_type_indexed_bitvec)]
theorem holTracePrefixMachineSemItree {σ : Type} {width : Nat} [NeZero width]
    {state projection : Type}
    (oracle : HolOracle σ) (ffiSt : σ)
    (mc : MachineConfig width state projection) (ms : state) (n : Nat) :
    tracePrefix 0 (oracle, ffiSt) (holMachineSemItree (mc, ms)) = ([], none) ∧
    tracePrefix (n + 1) (oracle, ffiSt) (holMachineSemItree (mc, ms)) =
      match holEval (mc, ms) with
      | .ret r => ([], some r)
      | .div => ([], none)
      | .vis (s, conf, ws) f =>
          match oracle s ffiSt conf ws with
          | .ret ffiSt' ws' =>
              if ws.length ≠ ws'.length ∧ n = 0 then ([], none)
              else if ws.length ≠ ws'.length then
                ([], some (TargetItreeResult.finalFFI (s, conf, ws) .failed))
              else
                let (io, res) := tracePrefix n (oracle, ffiSt')
                  (holMachineSemItree (f ws'))
                ({ name := s, configuration := conf,
                   bytes := ws.zip ws' } :: io, res)
          | .final outcome =>
              if n = 0 then ([], none)
              else ([], some (TargetItreeResult.finalFFI (s, conf, ws) outcome)) := by
  constructor
  · rfl
  · rw [holMachineSemItree_expand]
    cases holEval (mc, ms) with
    | ret r =>
        dsimp only
        exact targetTracePrefix_succ_ret n oracle ffiSt r
    | div =>
        dsimp only
        exact targetTracePrefix_succ_div n oracle ffiSt
    | vis e f =>
        rcases e with ⟨s, conf, ws⟩
        dsimp only
        rw [targetTracePrefix_succ_vis]
        cases hor : oracle s ffiSt conf ws with
        | final outcome =>
            dsimp only
            cases n with
            | zero =>
                simp [tracePrefix]
            | succ m =>
                simp [targetTracePrefix_succ_ret]
        | ret ffiSt' ws' =>
            dsimp only
            by_cases hlen : ws.length = ws'.length
            · simp [hlen]
            · have hne : ¬ (ws.length = ws'.length) := hlen
              cases n with
              | zero =>
                  simp [tracePrefix, hne]
              | succ m =>
                  simp [targetTracePrefix_succ_ret, hne]


private theorem holOptionSome_none_of_forall {α : Type} {P : α → Prop}
    (h : ∀ x, ¬ P x) : holOptionSome P = none := by
  classical
  unfold holOptionSome
  have hnex : ¬ ∃ x, P x := by
    rintro ⟨x, hx⟩
    exact h x hx
  simp [hnex]

private theorem holEvalTo_nonDiv_eq {width : Nat} [NeZero width]
    {state projection : Type}
    (i j : Nat) (mc : MachineConfig width state projection) (ms : state)
    (hi : holEvalTo i mc ms ≠ .div) (hj : holEvalTo j mc ms ≠ .div) :
    holEvalTo i mc ms = holEvalTo j mc ms := by
  have h1 := holEvalTo_evalTo' i mc ms
  have h2 := holEvalTo_evalTo' j mc ms
  have hndivi : (holEvalTo' i mc ms).1 ≠ .div := by
    rw [← h1]
    exact hi
  have hndivj : (holEvalTo' j mc ms).1 ≠ .div := by
    rw [← h2]
    exact hj
  have h := holEvalTo'_agree i mc ms (holEvalTo' i mc ms)
    (holEvalTo' j mc ms) j ⟨rfl, rfl, hndivi, hndivj⟩
  have hfst := congrArg Prod.fst h
  rw [h1, h2]
  exact hfst

private theorem holEval_eq_of_nonDiv {width : Nat} [NeZero width]
    {state projection : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ms : state)
    (h : holEvalTo k mc ms ≠ .div) :
    holEval (mc, ms) = holEvalTo k mc ms := by
  conv_lhs => unfold holEval
  cases hopt : holOptionSome (fun k : Nat => holEvalTo k mc ms ≠ .div) with
  | none =>
      have hn := holOptionSome_none hopt
      exact absurd h (hn k)
  | some j =>
      have hj := holOptionSome_some hopt
      exact holEvalTo_nonDiv_eq j k mc ms hj h

private theorem holEval_eq_of_evalTo_one {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (t : HolDivItreeNext (List (BitVec 8)) TargetItreeEvent TargetItreeResult
      (MachineConfig width state projection × state))
    (h : holEvalTo 1 mc ms = t) (ht : t ≠ .div) :
    holEval (mc, ms) = t := by
  have hne : holEvalTo 1 mc ms ≠ .div := by
    rw [h]
    exact ht
  rw [← h]
  exact holEval_eq_of_nonDiv 1 mc ms hne

private theorem holEval_eq_of_recursive {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (mc' : MachineConfig width state projection) (ms' : state)
    (hrec : ∀ j : Nat, holEvalTo (j + 1) mc ms = holEvalTo j mc' ms') :
    holEval (mc, ms) = holEval (mc', ms') := by
  have h0 : holEvalTo 0 mc ms = .div := rfl
  have hPiff : ∀ k : Nat,
      (holEvalTo (k + 1) mc ms ≠ .div) ↔ (holEvalTo k mc' ms' ≠ .div) := by
    intro k
    rw [hrec k]
  conv_lhs => unfold holEval
  cases hcur : holOptionSome (fun k : Nat => holEvalTo k mc ms ≠ .div) with
  | none =>
      have hn := holOptionSome_none hcur
      have hnextnone : holOptionSome
          (fun k : Nat => holEvalTo k mc' ms' ≠ .div) = none := by
        apply holOptionSome_none_of_forall
        intro k hk
        exact hn (k + 1) ((hPiff k).mpr hk)
      conv_rhs => unfold holEval
      simp only [hnextnone]
  | some j =>
      have hj := holOptionSome_some hcur
      cases j with
      | zero =>
          rw [h0] at hj
          exact absurd rfl hj
      | succ i =>
          have hnextnon : holEvalTo i mc' ms' ≠ .div := (hPiff i).mp hj
          rw [holEval_eq_of_nonDiv i mc' ms' hnextnon]
          exact hrec i


/-- HOL `eval` (`target_itreePropsScript.sml:353-454`): the one-step unfolding
    equation for the clock-independent target itree evaluator. -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval" 353 (words_as_type_indexed_bitvec)]
theorem holEval_expand {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state) :
    holEval (mc, ms) =
      if mc.progAddresses (mc.target.getPc ms) ∧
          mc.target.getPc ms ∉ mc.ffiEntryPcs then
        if encodedBytesInMemHOL mc.target.config (mc.target.getPc ms)
            (mc.target.getByte ms) mc.progAddresses then
          let ms1 := mc.target.next ms
          let (ms2, newOracle) := applyOracleHOL mc.nextInterfer ms1
          let mc := { mc with nextInterfer := newOracle }
          if ([ms, ms1, ms2].all mc.target.stateOk) = true ∧
              (∀ x, ¬ mc.progAddresses x →
                mc.target.getByte ms1 x = mc.target.getByte ms x) then
            holEval (mc, ms2)
          else .ret .error
        else .ret .error
      else if mc.target.getPc ms = mc.haltPc then
        if mc.target.getReg ms mc.ptrReg = 0 then .ret .termination
        else .ret .outOfMemory
      else if mc.target.getPc ms = mc.ccachePc then
        let (ms1, newOracle) := applyOracleHOL mc.ccacheInterfer
          (mc.target.getReg ms mc.ptrReg, mc.target.getReg ms mc.lenReg, ms)
        let mc := { mc with ccacheInterfer := newOracle }
        holEval (mc, ms1)
      else
        match Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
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
                      isValidMappedRead (mc.target.getPc ms) nb address reg pc'
                        mc.target ms mc.progAddresses then
                    let mc1 :=
                      { mc with ffiInterfer := holShiftSeq 1 mc.ffiInterfer }
                    .vis (.sharedMem .mappedRead, [nb], HolByte.wordToBytes ad false)
                      (fun newBytes : List (BitVec 8) =>
                        (mc1, mc.ffiInterfer 0 (ffiIndex, newBytes, ms)))
                  else .ret .error
                | .mappedWrite =>
                  if (if nb = 0 then ad.toNat % (width / 8) = 0 else True) ∧
                      mc.sharedAddresses ad ∧
                      isValidMappedWrite (mc.target.getPc ms) nb address reg pc'
                        mc.target ms mc.progAddresses then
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
                  holEval (mc1, mc.ffiInterfer 0 (ffiIndex, bytes2, ms))
                else
                  .vis (name, bytes, bytes2)
                    (fun newBytes : List (BitVec 8) =>
                      (mc1, mc.ffiInterfer 0 (ffiIndex, newBytes, ms)))
              | _ => .ret .error := by
  by_cases hprog : mc.progAddresses (mc.target.getPc ms) ∧
      mc.target.getPc ms ∉ mc.ffiEntryPcs
  · rw [ite_eq_left hprog]
    by_cases henc : encodedBytesInMemHOL mc.target.config (mc.target.getPc ms)
        (mc.target.getByte ms) mc.progAddresses
    · rw [ite_eq_left henc]
      dsimp only
      set ms1 := mc.target.next ms with hms1
      set p := applyOracleHOL mc.nextInterfer ms1 with hp
      set ms2 := p.1 with hms2
      set mc' := { mc with nextInterfer := p.2 } with hmc'
      by_cases hstate : ([ms, ms1, ms2].all mc'.target.stateOk) = true ∧
          (∀ x, ¬ mc'.progAddresses x →
            mc'.target.getByte ms1 x = mc'.target.getByte ms x)
      · dsimp only [mc', ms1, ms2, p] at hstate
        rw [ite_eq_left hstate]
        apply holEval_eq_of_recursive mc ms mc' ms2
        intro j
        simp only [holEvalTo]
        rw [ite_eq_left hprog, ite_eq_left henc]
        rw [ite_eq_left hstate]
      · dsimp only [mc', ms1, ms2, p] at hstate
        rw [ite_eq_right hstate]
        have h1 : holEvalTo 1 mc ms = .ret .error := by
          simp only [holEvalTo]
          rw [ite_eq_left hprog, ite_eq_left henc]
          rw [ite_eq_right hstate]
        exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
    · rw [ite_eq_right henc]
      have h1 : holEvalTo 1 mc ms = .ret .error := by
        simp only [holEvalTo]
        rw [ite_eq_left hprog, ite_eq_right henc]
      exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
  · rw [ite_eq_right hprog]
    by_cases hhalt : mc.target.getPc ms = mc.haltPc
    · rw [ite_eq_left hhalt]
      by_cases hreg : mc.target.getReg ms mc.ptrReg = 0
      · rw [ite_eq_left hreg]
        have h1 : holEvalTo 1 mc ms = .ret .termination := by
          simp only [holEvalTo]
          rw [ite_eq_right hprog, ite_eq_left hhalt, ite_eq_left hreg]
        exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
      · rw [ite_eq_right hreg]
        have h1 : holEvalTo 1 mc ms = .ret .outOfMemory := by
          simp only [holEvalTo]
          rw [ite_eq_right hprog, ite_eq_left hhalt, ite_eq_right hreg]
        exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
    · rw [ite_eq_right hhalt]
      by_cases hccache : mc.target.getPc ms = mc.ccachePc
      · rw [ite_eq_left hccache]
        dsimp only
        set p := applyOracleHOL mc.ccacheInterfer
          (mc.target.getReg ms mc.ptrReg, mc.target.getReg ms mc.lenReg, ms)
          with hp
        set ms1 := p.1 with hms1
        set mc' := { mc with ccacheInterfer := p.2 } with hmc'
        apply holEval_eq_of_recursive mc ms mc' ms1
        intro j
        simp only [holEvalTo]
        rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_left hccache]
      · rw [ite_eq_right hccache]
        cases hfind : Misc.findIndex (mc.target.getPc ms) mc.ffiEntryPcs 0 with
        | none =>
            dsimp only
            have h1 : holEvalTo 1 mc ms = .ret .error := by
              simp only [holEvalTo]
              rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
              rw [hfind]
            exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
        | some ffiIndex =>
            dsimp only
            cases hname : holEl ffiIndex mc.ffiNames with
            | sharedMem op =>
                dsimp only
                cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
                | none =>
                    dsimp only
                    have h1 : holEvalTo 1 mc ms = .ret .error := by
                      simp only [holEvalTo]
                      rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                      rw [hfind]
                      dsimp only
                      rw [hname]
                      dsimp only
                      rw [hlook]
                    exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
                | some info =>
                    dsimp only
                    rcases info with ⟨nb, address, reg, pc'⟩
                    cases address with
                    | addr r off =>
                        cases op with
                        | mappedRead =>
                            dsimp only
                            by_cases hguard :
                                (if nb = 0 then
                                  (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                                else True) ∧
                                mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                                isValidMappedRead (mc.target.getPc ms) nb (.addr r off)
                                  reg pc' mc.target ms mc.progAddresses
                            · rw [ite_eq_left hguard]
                              have h1 : holEvalTo 1 mc ms =
                                  .vis (.sharedMem .mappedRead, [nb],
                                    HolByte.wordToBytes
                                      (mc.target.getReg ms r + off) false)
                                    (fun newBytes : List (BitVec 8) =>
                                      ({ mc with ffiInterfer :=
                                          holShiftSeq 1 mc.ffiInterfer },
                                        mc.ffiInterfer 0 (ffiIndex, newBytes, ms))) := by
                                simp only [holEvalTo]
                                rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                                rw [hfind]
                                dsimp only
                                rw [hname]
                                dsimp only
                                rw [hlook]
                                dsimp only
                                rw [ite_eq_left hguard]
                              exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
                            · rw [ite_eq_right hguard]
                              have h1 : holEvalTo 1 mc ms = .ret .error := by
                                simp only [holEvalTo]
                                rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                                rw [hfind]
                                dsimp only
                                rw [hname]
                                dsimp only
                                rw [hlook]
                                dsimp only
                                rw [ite_eq_right hguard]
                              exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
                        | mappedWrite =>
                            dsimp only
                            by_cases hguard :
                                (if nb = 0 then
                                  (mc.target.getReg ms r + off).toNat % (width / 8) = 0
                                else True) ∧
                                mc.sharedAddresses (mc.target.getReg ms r + off) ∧
                                isValidMappedWrite (mc.target.getPc ms) nb (.addr r off)
                                  reg pc' mc.target ms mc.progAddresses
                            · rw [ite_eq_left hguard]
                              have h1 : holEvalTo 1 mc ms =
                                  .vis (.sharedMem .mappedWrite, [nb],
                                    (if nb = 0 then
                                      HolByte.wordToBytes (mc.target.getReg ms reg) false
                                    else HolByte.wordToBytesAux nb.toNat
                                      (mc.target.getReg ms reg) false) ++
                                    HolByte.wordToBytes
                                      (mc.target.getReg ms r + off) false)
                                    (fun newBytes : List (BitVec 8) =>
                                      ({ mc with ffiInterfer :=
                                          holShiftSeq 1 mc.ffiInterfer },
                                        mc.ffiInterfer 0 (ffiIndex, newBytes, ms))) := by
                                simp only [holEvalTo]
                                rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                                rw [hfind]
                                dsimp only
                                rw [hname]
                                dsimp only
                                rw [hlook]
                                dsimp only
                                rw [ite_eq_left hguard]
                              exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
                            · rw [ite_eq_right hguard]
                              have h1 : holEvalTo 1 mc ms = .ret .error := by
                                simp only [holEvalTo]
                                rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                                rw [hfind]
                                dsimp only
                                rw [hname]
                                dsimp only
                                rw [hlook]
                                dsimp only
                                rw [ite_eq_right hguard]
                              exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
            | extCall callName =>
                dsimp only
                cases hlook : sptAListLookup ffiIndex mc.mmioInfo with
                | some _ =>
                    dsimp only
                    have h1 : holEvalTo 1 mc ms = .ret .error := by
                      simp only [holEvalTo]
                      rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                      rw [hfind]
                      dsimp only
                      rw [hname]
                      dsimp only
                      rw [hlook]
                    exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
                | none =>
                    dsimp only
                    cases hread : readFfiBytearraysHOL mc ms with
                    | mk b1 b2 =>
                        cases b1 with
                        | none =>
                            dsimp only
                            have h1 : holEvalTo 1 mc ms = .ret .error := by
                              simp only [holEvalTo]
                              rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                              rw [hfind]
                              dsimp only
                              rw [hname]
                              dsimp only
                              rw [hlook]
                              dsimp only
                              rw [hread]
                            exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
                        | some bytes =>
                            cases b2 with
                            | none =>
                                dsimp only
                                have h1 : holEvalTo 1 mc ms = .ret .error := by
                                  simp only [holEvalTo]
                                  rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                                  rw [hfind]
                                  dsimp only
                                  rw [hname]
                                  dsimp only
                                  rw [hlook]
                                  dsimp only
                                  rw [hread]
                                exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)
                            | some bytes2 =>
                                dsimp only
                                by_cases hguard : HolFfiName.extCall callName =
                                    HolFfiName.extCall (MlString.implode [])
                                · rw [ite_eq_left hguard]
                                  apply holEval_eq_of_recursive mc ms
                                    { mc with ffiInterfer :=
                                        holShiftSeq 1 mc.ffiInterfer }
                                    (mc.ffiInterfer 0 (ffiIndex, bytes2, ms))
                                  intro j
                                  simp only [holEvalTo]
                                  rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                                  rw [hfind]
                                  dsimp only
                                  rw [hname]
                                  dsimp only
                                  rw [hlook]
                                  dsimp only
                                  rw [hread]
                                  dsimp only
                                  rw [ite_eq_left hguard]
                                · rw [ite_eq_right hguard]
                                  have h1 : holEvalTo 1 mc ms =
                                      .vis (.extCall callName, bytes, bytes2)
                                        (fun newBytes : List (BitVec 8) =>
                                          ({ mc with ffiInterfer :=
                                              holShiftSeq 1 mc.ffiInterfer },
                                            mc.ffiInterfer 0 (ffiIndex, newBytes, ms))) := by
                                    simp only [holEvalTo]
                                    rw [ite_eq_right hprog, ite_eq_right hhalt, ite_eq_right hccache]
                                    rw [hfind]
                                    dsimp only
                                    rw [hname]
                                    dsimp only
                                    rw [hlook]
                                    dsimp only
                                    rw [hread]
                                    dsimp only
                                    rw [ite_eq_right hguard]
                                  exact holEval_eq_of_evalTo_one mc ms _ h1 (by simp)


/-- HOL `eval_alt_def` (`target_itreePropsScript.sml:456-473`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_alt_def" 456 (words_as_type_indexed_bitvec)]
theorem holEval_alt_def {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state) :
    holEval (mc, ms) =
      match holOptionSome (fun k : Nat =>
        ∀ (mc' : MachineConfig width state projection) (ms' : state),
          holEvalTo' k mc ms ≠ (.div, mc', ms')) with
      | none => .div
      | some k => (holEvalTo' k mc ms).1 := by
  have hPQ : ∀ k : Nat,
      (holEvalTo k mc ms ≠ .div) ↔
        ∀ (mc' : MachineConfig width state projection) (ms' : state),
          holEvalTo' k mc ms ≠ (.div, mc', ms') := by
    intro k
    rw [holEvalTo_evalTo' k mc ms]
    constructor
    · intro h mc' ms' heq
      have hfst : (holEvalTo' k mc ms).1 = .div := by
        rw [heq]
      exact h hfst
    · intro h hfst
      rcases hres : holEvalTo' k mc ms with ⟨tree, mc0, ms0⟩
      rw [hres] at hfst
      simp only at hfst
      exact h mc0 ms0 (by rw [hres, hfst])
  conv_lhs => unfold holEval
  cases hQ : holOptionSome (fun k : Nat =>
      ∀ (mc' : MachineConfig width state projection) (ms' : state),
        holEvalTo' k mc ms ≠ (.div, mc', ms')) with
  | none =>
      have hQnone := holOptionSome_none hQ
      have hPnone : holOptionSome (fun k : Nat => holEvalTo k mc ms ≠ .div) = none := by
        apply holOptionSome_none_of_forall
        intro k hk
        exact hQnone k ((hPQ k).mp hk)
      simp only [hPnone]
  | some k =>
      have hQk := holOptionSome_some hQ
      have hkNon : (holEvalTo' k mc ms).1 ≠ .div := by
        have hp : holEvalTo k mc ms ≠ .div := (hPQ k).mpr hQk
        rw [holEvalTo_evalTo' k mc ms] at hp
        exact hp
      cases hP : holOptionSome (fun k : Nat => holEvalTo k mc ms ≠ .div) with
      | none =>
          have hPnone := holOptionSome_none hP
          exact absurd ((hPQ k).mpr hQk) (hPnone k)
      | some j =>
          have hPj := holOptionSome_some hP
          have hjNon : (holEvalTo' j mc ms).1 ≠ .div := by
            rw [← holEvalTo_evalTo' j mc ms]
            exact hPj
          have heq := holEvalTo'_agree j mc ms (holEvalTo' j mc ms)
            (holEvalTo' k mc ms) k ⟨rfl, rfl, hjNon, hkNon⟩
          have hfst := congrArg Prod.fst heq
          dsimp only
          change holEvalTo j mc ms = (holEvalTo' k mc ms).1
          rw [holEvalTo_evalTo' j mc ms]
          exact hfst

/-- HOL `eval_prefix` (`target_itreePropsScript.sml:475-484`). -/
@[hol "cakeml/compiler/backend/semantics/target_itreePropsScript.sml"
  "eval_prefix" 475 (words_as_type_indexed_bitvec)]
theorem holEval_prefix {width : Nat} [NeZero width]
    {state projection : Type}
    (k : Nat) (mc : MachineConfig width state projection) (ms : state)
    (mc' : MachineConfig width state projection) (ms' : state)
    (hprem : holEvalTo' k mc ms = (.div, mc', ms')) :
    holEval (mc, ms) = holEval (mc', ms') := by
  have hadd : ∀ m : Nat, holEvalTo' (m + k) mc ms = holEvalTo' m mc' ms' := by
    intro m
    rw [holEvalTo'_add m k mc ms, hprem]
  cases hnext : holOptionSome
      (fun m : Nat => holEvalTo m mc' ms' ≠ .div) with
  | some m =>
      have hm := holOptionSome_some hnext
      have hcurNon : holEvalTo (m + k) mc ms ≠ .div := by
        intro hdiv
        apply hm
        have eqv : holEvalTo (m + k) mc ms = holEvalTo m mc' ms' := by
          rw [holEvalTo_evalTo' (m + k) mc ms, hadd m,
            ← holEvalTo_evalTo' m mc' ms']
        rw [eqv] at hdiv
        exact hdiv
      have hcurEq : holEval (mc, ms) = holEvalTo (m + k) mc ms :=
        holEval_eq_of_nonDiv (m + k) mc ms hcurNon
      have hnextEq : holEval (mc', ms') = holEvalTo m mc' ms' :=
        holEval_eq_of_nonDiv m mc' ms' hm
      have eqv : holEvalTo (m + k) mc ms = holEvalTo m mc' ms' := by
        rw [holEvalTo_evalTo' (m + k) mc ms, hadd m,
          ← holEvalTo_evalTo' m mc' ms']
      rw [hcurEq, hnextEq, eqv]
  | none =>
      have hn := holOptionSome_none hnext
      have hcurnone : holOptionSome
          (fun n : Nat => holEvalTo n mc ms ≠ .div) = none := by
        apply holOptionSome_none_of_forall
        intro n hn'
        by_cases hle : n ≤ k
        · have hdiv := holEvalTo'_remove_clock k mc ms (.div, mc', ms') n
            ⟨hprem, rfl, hle⟩
          rw [holEvalTo_evalTo' n mc ms] at hn'
          exact hn' hdiv
        · have hgt : k < n := by omega
          have hn_eq : n = (n - k) + k := by omega
          have hnextdiv : holEvalTo (n - k) mc' ms' = .div := by
            by_contra hne
            exact hn (n - k) hne
          have hupper : holEvalTo n mc ms = .div := by
            rw [hn_eq]
            rw [holEvalTo_evalTo' ((n - k) + k) mc ms]
            rw [hadd (n - k)]
            rw [← holEvalTo_evalTo' (n - k) mc' ms']
            exact hnextdiv
          rw [hupper] at hn'
          exact hn' rfl
      conv_lhs => unfold holEval
      conv_rhs => unfold holEval
      rw [hcurnone, hnext]

end Flapjack
