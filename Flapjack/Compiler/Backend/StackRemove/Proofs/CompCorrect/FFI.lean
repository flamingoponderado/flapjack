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

/-- An FFI call returns as many bytes as it was given, so the array that it
overwrites can be read at the returned length; Flapjack infrastructure with no
independent HOL declaration. -/
private theorem readBytearray_returned {width : Nat} [NeZero width] {F : Type}
    {address : BitVec width} {count : Nat} {load : BitVec width → Option (BitVec 8)}
    {ffi newFfi : HolFfiState F} {name : HolFfiName}
    {configuration bytes newBytes : List (BitVec 8)}
    (read : readBytearrayWordHOL address count load = some bytes)
    (call : callFFIHOL ffi name configuration bytes = .ret newFfi newBytes) :
    readBytearrayWordHOL address newBytes.length load = some bytes := by
  rw [callFFILengthHOL ffi name configuration bytes newBytes newFfi call,
    readBytearrayGenericHOL_length address count load bytes read]
  exact read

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
  have reads (address : BitVec width) (count : Nat)
      (read : (readBytearrayWordHOL address count
        (memLoadByteAuxExact source.memory source.mdomain source.be)).isSome) :
      readBytearrayWordHOL address count
          (memLoadByteAuxExact target.memory target.mdomain target.be) =
        readBytearrayWordHOL address count
          (memLoadByteAuxExact source.memory source.mdomain source.be) := by
    obtain ⟨bytes, found⟩ := Option.isSome_iff_exists.mp read
    rw [found]
    exact BytearrayReads.readBytearrayImp jump bounds pointer count address source target bytes
      ⟨relation, found⟩
  have targetRun := evaluate_ffi name ptr len ptr2 len2 ret target
  rw [ffiEq] at targetRun
  rw [evaluate_ffi, lenEq, ptrEq, len2Eq, ptr2Eq] at sourceRun
  case_eqs at sourceRun
  case h_1 =>
    refine ⟨0, target, ?_, ffiEq⟩
    simpa only [comp, Nat.zero_add] using targetRun.trans (by simp only [Option.isSome_some, *])
  case h_2 =>
    have call := ‹callFFIHOL source.ffi (.extCall name) _ _ = .ret _ _›
    refine ⟨0, _, ?_, stateRelFfiWriteback jump bounds pointer source target _ _ _ _
      relation (readBytearray_returned ‹_› call)⟩
    simpa only [comp, Nat.zero_add] using targetRun.trans (by simp only [Option.isSome_some, *])

end Flapjack.Compiler.Backend.StackRemove.CompCorrect.FFI
