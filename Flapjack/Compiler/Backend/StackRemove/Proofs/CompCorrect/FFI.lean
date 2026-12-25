module

public import Flapjack.Compiler.Backend.StackRemove.Proofs.CompCorrect.ShMemOp
public import Flapjack.Compiler.Backend.StackRemove.Proofs.BytearrayReads
public import Flapjack.Compiler.Backend.StackRemove.Proofs.WriteBytearrayFrame
public import Flapjack.Compiler.Backend.StackRemove
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

namespace Flapjack.Compiler.Backend.StackRemove.CompCorrect.FFI
open Flapjack Compiler.Backend.StackLang StackSemEvaluate StackSemStateOps

/-- Flapjack-specific factoring of the returning FFI case; no independent HOL
declaration is claimed. The original relation supplies every saved reserved
register and the separated memory frame. Only the actual successful read
needed by the original bytearray frame theorem is required. -/
theorem stateRelFfiWriteback {width : Nat} [NeZero width] {C F : Type}
    (jump : Bool) (bounds : BitVec width × BitVec width) (pointer : Nat)
    (source target : StackSemStateFiniteExact width C F)
    (address : BitVec width) (bytes readBytes : List (BitVec 8)) (ffi : HolFfiState F)
    (relation : stateRelHOL jump bounds pointer source target)
    (read : readBytearrayWordHOL address bytes.length
      (memLoadByteAuxExact source.memory source.mdomain source.be) = some readBytes) :
    stateRelHOL jump bounds pointer
      {source with
        memory := writeBytearrayExact address bytes source.memory source.mdomain source.be
        regs := restrictIn source.regs source.ffiSaveRegs
        fpRegs := HolFiniteMapExact.empty
        ffi := ffi}
      {target with
        memory := writeBytearrayExact address bytes target.memory target.mdomain target.be
        regs := restrictIn target.regs target.ffiSaveRegs
        fpRegs := HolFiniteMapExact.empty
        ffi := ffi} := by
  simp only [stateRelHOL] at relation
  rcases relation with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25⟩
  have registers : ∀ register, register < pointer →
      (restrictIn target.regs target.ffiSaveRegs).lookup register =
      (restrictIn source.regs source.ffiSaveRegs).lookup register := by
    intro register below
    simp only [restrictIn_lookup, h10, h18 register below]
  have heapSave := h22 (pointer + 2) (Or.inr (Or.inr rfl))
  have baseSave := h22 (pointer + 1) (Or.inr (Or.inl rfl))
  have pointerSave := h22 pointer (Or.inl rfl)
  simp only [stateRelHOL, restrictIn_lookup, heapSave, baseSave, pointerSave, ite_true]
  refine ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,True.intro,h10,True.intro,h12,h13,h14,h15,h16,h17,registers,h19,h20,h21,h22,h23,h24,?_⟩
  cases baseRead : target.regs.lookup (pointer + 1) with
  | none => simp [baseRead] at h25
  | some value =>
    cases value with
    | loc block offset => simp [baseRead] at h25
    | word base =>
      simp only [baseRead] at h25 ⊢
      refine ⟨h25.1,h25.2.1,h25.2.2.1,h25.2.2.2.1,?_⟩
      simp only [← SetSep.starAssoc] at h25 ⊢
      have updated := writeBytearrayFrame bytes address source.memory source.mdomain source.be readBytes
        _ target.memory target.mdomain ⟨h25.2.2.2.2, read⟩
      simpa only [h6] using updated

/-- Canonical owning-state roundtrip for the representation qualifier;
Flapjack infrastructure with no independent HOL declaration. -/
theorem holFmapAsFiniteSupportRelationWitness_StackSemStateFiniteExact
    {width : Nat} [NeZero width] {C F : Type} :
    (∀ (state : StackSemStateBroad width C F) (h : state.FiniteSupport),
      (StackSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : StackSemStateFiniteExact width C F,
      StackSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  StackSemStateSupport.holFmapAsFiniteSupportWitness

/-- Full original FFI case (2081–2098), with the original four premises,
actual mlstring identifier, native evaluator and FFI result. Byte reads and
framed writeback on the target are proved from the original relation. -/
@[hol "cakeml/compiler/backend/proofs/stack_removeProofScript.sml" "comp_correct"
  (fmap_as_finite_support_relation := [StackSemStateFiniteExact.regs,
    StackSemStateFiniteExact.fpRegs, StackSemStateFiniteExact.store])
  (words_as_type_indexed_bitvec)]
theorem compCorrectFFI {width : Nat} [NeZero width] {C F : Type}
    (name : Basis.Pure.MlString.MlString) (ptr len ptr2 len2 ret : Nat)
    (source : StackSemStateFiniteExact width C F) (result : Option (StackSemResult width))
    (postSource target : StackSemStateFiniteExact width C F)
    (pointer : Nat) (bounds : BitVec width × BitVec width) (jump : Bool)
    (hypothesis : evaluate (.ffi name ptr len ptr2 len2 ret, source) = (result, postSource) ∧
      result ≠ some .error ∧ stateRelHOL jump bounds pointer source target ∧
      StackProps.regBound (.ffi name ptr len ptr2 len2 ret : HolProg width) pointer) :
    ∃ clock postTarget,
      evaluate (comp jump bounds pointer (.ffi name ptr len ptr2 len2 ret),
        {target with clock := clock + target.clock}) = (result, postTarget) ∧
      (match result with
       | some (.halt _) | some .timeOut | some (.finalFFI _) => postTarget.ffi = postSource.ffi
       | _ => stateRelHOL jump bounds pointer postSource postTarget) := by
  rcases hypothesis with ⟨sourceRun, notError, relation, bound⟩
  change ptr < pointer ∧ len < pointer ∧ ptr2 < pointer ∧ len2 < pointer ∧ ret < pointer at bound
  have ptrEq := RelationLaws.stateRelGetVar jump bounds pointer ptr source target ⟨relation,bound.1⟩
  have lenEq := RelationLaws.stateRelGetVar jump bounds pointer len source target ⟨relation,bound.2.1⟩
  have ptr2Eq := RelationLaws.stateRelGetVar jump bounds pointer ptr2 source target ⟨relation,bound.2.2.1⟩
  have len2Eq := RelationLaws.stateRelGetVar jump bounds pointer len2 source target ⟨relation,bound.2.2.2.1⟩
  have ffiEq : target.ffi = source.ffi :=
    (RelationLaws.stateRelConst jump bounds pointer source target relation).2.2.2.2.1
  rw [evaluate_ffi] at sourceRun
  case_eqs at sourceRun
  case h_1 =>
    rename_i _x6 _x5 _x4 _x3 w1 w2 w3 w4 hlen hptr hlen2 hptr2 _x2 _x1 bytes bytes2
      hread1 hread2 _x outcome hcall
    have targetRead1 := BytearrayReads.readBytearrayImp jump bounds pointer w1.toNat w2 source
      target bytes ⟨relation, hread1⟩
    have targetRead2 := BytearrayReads.readBytearrayImp jump bounds pointer w3.toNat w4 source
      target bytes2 ⟨relation, hread2⟩
    refine ⟨0, target, ?_, ffiEq⟩
    simpa only [comp, Nat.zero_add] using
      (evaluate_ffi name ptr len ptr2 len2 ret target).trans (by
        simp only [← lenEq, ← ptrEq, ← len2Eq, ← ptr2Eq, hlen, hptr, hlen2, hptr2,
          targetRead1, targetRead2, ffiEq, hcall])
  case h_2 =>
    rename_i _x6 _x5 _x4 _x3 w1 w2 w3 w4 hlen hptr hlen2 hptr2 _x2 _x1 bytes bytes2
      hread1 hread2 _x newFfi newBytes hcall
    have targetRead1 := BytearrayReads.readBytearrayImp jump bounds pointer w1.toNat w2 source
      target bytes ⟨relation, hread1⟩
    have targetRead2 := BytearrayReads.readBytearrayImp jump bounds pointer w3.toNat w4 source
      target bytes2 ⟨relation, hread2⟩
    have returnedLength := callFFILengthHOL source.ffi (.extCall name) bytes bytes2 newBytes
      newFfi hcall
    have readLength := readBytearrayGenericHOL_length w4 w3.toNat
      (memLoadByteAuxExact source.memory source.mdomain source.be) bytes2 hread2
    have writeRead : readBytearrayWordHOL w4 newBytes.length
        (memLoadByteAuxExact source.memory source.mdomain source.be) = some bytes2 := by
      rw [returnedLength, readLength]
      exact hread2
    refine ⟨0, { target with
      memory := writeBytearrayExact w4 newBytes target.memory target.mdomain target.be
      regs := restrictIn target.regs target.ffiSaveRegs
      fpRegs := HolFiniteMapExact.empty
      ffi := newFfi }, ?_, ?_⟩
    · simpa only [comp, Nat.zero_add] using
        (evaluate_ffi name ptr len ptr2 len2 ret target).trans (by
          simp only [← lenEq, ← ptrEq, ← len2Eq, ← ptr2Eq, hlen, hptr, hlen2, hptr2,
            targetRead1, targetRead2, ffiEq, hcall])
    · exact stateRelFfiWriteback jump bounds pointer source target w4 newBytes bytes2 newFfi
        relation writeRead

end Flapjack.Compiler.Backend.StackRemove.CompCorrect.FFI
