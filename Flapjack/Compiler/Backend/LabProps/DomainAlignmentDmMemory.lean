module

public import Flapjack.Compiler.Backend.LabProps.DomainAlignmentWordMemory
public import Flapjack.Compiler.Backend.LabSem.Inst
public import Flapjack.Compiler.Backend.LabSem.MemOperandProps

@[expose] public section

namespace Flapjack.Compiler.Backend.LabProps
open Flapjack Flapjack.Compiler.Backend.LabSem Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Backend.LabToTarget

/-- Flapjack-only guard consequence at the original good word dimensions. -/
private theorem alignedBase {width : Nat} [NeZero width] (hw : goodDimindex width)
    (x : BitVec width) : holByteAligned (riscvByteAlignHOL x) = true := by
  rw [riscvByteAlignHOL_eq hw]
  apply (holAligned_word_iff hw _).2
  rw [holByteAlign_toNat hw]
  exact Nat.mul_mod_left _ _

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "mem_load32_align_dm"
  (words_as_type_indexed_bitvec)]
theorem memLoad32AlignDM {width : Nat} [NeZero width] {C : Type} {F : Type}
    (n : Nat) (a : HolAddr width) (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    goodDimindex width → memLoad32 n a (alignDm s) = alignDm (memLoad32 n a s) := by
  intro hw
  simp only [memLoad32,addrAlignDM]
  simp only [alignDm,memLoad32Exact,alignedBase hw,Bool.and_true,updReg,assertState]
  all_goals repeat' first | rfl | split

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "mem_load_byte_align_dm"
  (words_as_type_indexed_bitvec)]
theorem memLoadByteAlignDM {width : Nat} [NeZero width] {C : Type} {F : Type}
    (n : Nat) (a : HolAddr width) (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    goodDimindex width → memLoadByte n a (alignDm s) = alignDm (memLoadByte n a s) := by
  intro hw
  simp only [memLoadByte,addrAlignDM]
  simp only [alignDm,memLoadByteAuxExact,alignedBase hw,Bool.and_true,updReg,assertState]
  all_goals repeat' first | rfl | split

/-- The same for `loadU`, whose bytes are read through their aligned words. -/
theorem memLoadUAlignDM {width : Nat} [NeZero width] {C : Type} {F : Type}
    (n : Nat) (a : HolAddr width) (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    goodDimindex width → memLoadU n a (alignDm s) = alignDm (memLoadU n a s) := by
  intro hw
  have hbytes : ∀ x, memLoadUExact (alignDm s).memory (alignDm s).memDomain x =
      memLoadUExact s.memory s.memDomain x := by
    intro x
    have hf : memLoadByteAuxExact (alignDm s).memory (alignDm s).memDomain false =
        memLoadByteAuxExact s.memory s.memDomain false := by
      funext y
      simp only [alignDm,memLoadByteAuxExact,alignedBase hw,Bool.and_true]
    simp only [memLoadUExact,hf]
  simp only [memLoadU,addrAlignDM,hbytes]
  simp only [alignDm,updReg,assertState]
  all_goals repeat' first | rfl | split

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "mem_store32_align_dm"
  (words_as_type_indexed_bitvec)]
theorem memStore32AlignDM {width : Nat} [NeZero width] {C : Type} {F : Type}
    (n : Nat) (a : HolAddr width) (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    goodDimindex width → memStore32 n a (alignDm s) = alignDm (memStore32 n a s) := by
  intro hw
  simp only [memStore32,addrAlignDM]
  simp only [alignDm,memStore32Exact,alignedBase hw,Bool.and_true,assertState]
  all_goals repeat' first | rfl | split

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "mem_store_byte_align_dm"
  (words_as_type_indexed_bitvec)]
theorem memStoreByteAlignDM {width : Nat} [NeZero width] {C : Type} {F : Type}
    (n : Nat) (a : HolAddr width) (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    goodDimindex width → memStoreByte n a (alignDm s) = alignDm (memStoreByte n a s) := by
  intro hw
  simp only [memStoreByte,addrAlignDM]
  simp only [alignDm,memStoreByteAuxExact,alignedBase hw,Bool.and_true,assertState]
  all_goals repeat' first | rfl | split

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "mem_op_align_dm"
  (words_as_type_indexed_bitvec)]
theorem memOpAlignDM {width : Nat} [NeZero width] {C : Type} {F : Type}
    (m : HolMemop) (n : Nat) (a : HolAddr width)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    goodDimindex width → memOp m n a (alignDm s) = alignDm (memOp m n a s) := by
  intro hw
  cases m <;> simp only [memOp,memLoadAlignDM n a s hw,memStoreAlignDM n a s hw,
    memLoad32AlignDM n a s hw,memLoadUAlignDM n a s hw,memLoadByteAlignDM n a s hw,
    memStore32AlignDM n a s hw,memStoreByteAlignDM n a s hw,assertAlignDM]

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "asm_inst_align_dm"
  (words_as_type_indexed_bitvec)]
theorem asmInstAlignDM {width : Nat} [NeZero width] {C : Type} {F : Type}
    (i : HolInst width) (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    goodDimindex width → asmInst i (alignDm s) = alignDm (asmInst i s) := by
  intro hw
  cases i <;> simp only [asmInst,arithUpdAlignDM,fpUpdAlignDM,memOpAlignDM _ _ _ s hw,
    updRegAlignDM]

/-- As `asmInstAlignDM`, for the instructions that HOL does not have. -/
theorem asmExtAlignDM {width : Nat} [NeZero width] {C F : Type}
    (i : AsmExt) (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    goodDimindex width → asmExt i (alignDm s) = alignDm (asmExt i s) := by
  intro hw
  cases i with
  | storeImm base offset value =>
    simp only [asmExt, storeValue, addrAlignDM]
    cases addrValue (.addr base (BitVec.ofInt width offset)) s with
    | none => rfl
    | some target => simp only [alignDm, updMem, assertState, alignedDomainWord hw]
  | address operation address =>
    simp only [asmExt, asmAddress]
    have h : displacement address (alignDm s) = displacement address s := rfl
    rw [h]
    cases displacement address s with
    | none => rfl
    | some value => exact asmInstAlignDM _ s hw

private theorem loadValueAlignDM {width : Nat} [NeZero width] {C F : Type}
    (m : HolMemop) (base : Nat) (offset : Int)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) (hw : goodDimindex width) :
    loadValue m base offset (alignDm s) = loadValue m base offset s := by
  simp only [loadValue, asmInstAlignDM _ _ hw]
  rfl

theorem memCompareAlignDM {width : Nat} [NeZero width] {C F : Type}
    (c : HolCmp) (o : MemCompare) (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    goodDimindex width → memCompare c o (alignDm s) = memCompare c o s := by
  intro hw
  cases o <;> simp only [memCompare, loadValueAlignDM _ _ _ _ hw] <;> rfl

end Flapjack.Compiler.Backend.LabProps
