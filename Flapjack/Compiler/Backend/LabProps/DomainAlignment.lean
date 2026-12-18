module

public import Flapjack.Compiler.Backend.LabSem.State
public import Flapjack.Compiler.Encoders.Asm
public import Flapjack.Misc.Alignment

@[expose] public section

/-! ## The `LOG2 0` parametric model

HOL `byte_align`/`byte_aligned` (`alignmentScript.sml:23-29`) clear the
`LOG2 (dimindex DIV 8)` low bits, and at widths below 8 that argument is zero,
where HOL's `LOG2 0` is unconstrained.  The declarations below keep that one
value as an explicit `log2Zero` parameter — the reviewed `Log2ZeroParametric`
model — so each alignment proof uses the *same* value on both sides at every
width.  At widths of at least 8 the production `riscvByteAlignHOL` is
`holAlign (Nat.log2 (width DIV 8))` and `holByteAligned` uses the same value by
`holLOG2_eq_log2`, so the parametric statements specialise to production.
-/

namespace Flapjack

/-- HOL `byte_align` (`alignmentScript.sml:23`) with the unconstrained `LOG2 0`
    value as an explicit parameter. -/
def holByteAlignLog2Zero {width : Nat} [NeZero width] (log2Zero : Nat)
    (address : BitVec width) : BitVec width :=
  holAlign log2Zero address

/-- HOL `byte_aligned` (`alignmentScript.sml:27`) with the unconstrained
    `LOG2 0` value as an explicit parameter. -/
def holByteAlignedLog2Zero {width : Nat} [NeZero width] (log2Zero : Nat)
    (address : BitVec width) : Bool :=
  holAligned log2Zero address

/-- Production `riscvByteAlignHOL` is `holAlign` at `Nat.log2 (width DIV 8)`.
    Untagged infrastructure. -/
theorem riscvByteAlignHOL_eq_holAlign {width : Nat} [NeZero width]
    (address : BitVec width) :
    riscvByteAlignHOL address = holAlign (Nat.log2 (width / 8)) address := by
  rw [riscvByteAlignHOL, holAlign_eq_shift]

/-- HOL `wordSem$mem_load_32_def` (`wordSemScript.sml:70-81`) over the
    `LOG2 0` parametric byte alignment. -/
def memLoad32ExactLog2Zero {width : Nat} [NeZero width] (log2Zero : Nat)
    (memory : BitVec width → WordLocW width) (domain : BitVec width → Bool)
    (bigEndian : Bool) (address : BitVec width) : Option (BitVec 32) :=
  if riscvAlignedHOL 2 address then
    match memory (holByteAlignLog2Zero log2Zero address) with
    | .loc _ _ => none
    | .word v =>
        if domain (holByteAlignLog2Zero log2Zero address) then
          some (wordOfBytesHOL8 bigEndian (0 : BitVec 32)
            [getByteHOL8 address v bigEndian, getByteHOL8 (address + 1) v bigEndian,
             getByteHOL8 (address + 2) v bigEndian, getByteHOL8 (address + 3) v bigEndian])
        else none
  else none

/-- HOL `wordSem$mem_store_32_def` (`wordSemScript.sml:84-98`) over the
    `LOG2 0` parametric byte alignment. -/
def memStore32ExactLog2Zero {width : Nat} [NeZero width] (log2Zero : Nat)
    (memory : BitVec width → WordLocW width) (domain : BitVec width → Bool)
    (bigEndian : Bool) (address : BitVec width) (hw : BitVec 32) :
    Option (BitVec width → WordLocW width) :=
  if riscvAlignedHOL 2 address then
    match memory (holByteAlignLog2Zero log2Zero address) with
    | .word v =>
        if domain (holByteAlignLog2Zero log2Zero address) then
          let v0 := setByteHOL8 address (getByteHOL8 (0 : BitVec 32) hw bigEndian) v bigEndian
          let v1 := setByteHOL8 (address + 1) (getByteHOL8 (1 : BitVec 32) hw bigEndian) v0
            bigEndian
          let v2 := setByteHOL8 (address + 2) (getByteHOL8 (2 : BitVec 32) hw bigEndian) v1
            bigEndian
          let v3 := setByteHOL8 (address + 3) (getByteHOL8 (3 : BitVec 32) hw bigEndian) v2
            bigEndian
          some (fun a => if a = holByteAlignLog2Zero log2Zero address then .word v3 else memory a)
        else none
    | _ => none
  else none

/-- HOL `wordSem$mem_load_byte_aux_def` (`wordSemScript.sml:159-166`) over the
    `LOG2 0` parametric byte alignment. -/
def memLoadByteAuxExactLog2Zero {width : Nat} [NeZero width] (log2Zero : Nat)
    (memory : BitVec width → WordLocW width) (domain : BitVec width → Bool)
    (bigEndian : Bool) (address : BitVec width) : Option (BitVec 8) :=
  match memory (holByteAlignLog2Zero log2Zero address) with
  | .loc _ _ => none
  | .word v =>
      if domain (holByteAlignLog2Zero log2Zero address) then
        some (getByteHOL8 address v bigEndian)
      else none

/-- HOL `wordSem$mem_store_byte_aux_def` (`wordSemScript.sml:168-175`) over the
    `LOG2 0` parametric byte alignment. -/
def memStoreByteAuxExactLog2Zero {width : Nat} [NeZero width] (log2Zero : Nat)
    (memory : BitVec width → WordLocW width) (domain : BitVec width → Bool)
    (bigEndian : Bool) (address : BitVec width) (byte : BitVec 8) :
    Option (BitVec width → WordLocW width) :=
  match memory (holByteAlignLog2Zero log2Zero address) with
  | .word v =>
      if domain (holByteAlignLog2Zero log2Zero address) then
        some (fun a => if a = holByteAlignLog2Zero log2Zero address then
          .word (setByteHOL8 address byte v bigEndian) else memory a)
      else none
  | _ => none

end Flapjack

namespace Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Backend.LabSem Flapjack.Compiler.Encoders.Asm

/-! Literal domain projections used by original LabProps alignment proofs.
HOL byte_aligned is the canonical holByteAligned predicate, preserving
unconstrained HOL LOG2 0 when width DIV 8 is zero. Bool conjunction is
the native HOL set intersection.
No word-width guard beyond the reviewed positive-width carrier is added.
-/

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "align_dm_def"
  (words_as_type_indexed_bitvec)]
noncomputable def alignDm {width : Nat} [NeZero width] {C F : Type} (s : Flapjack.Compiler.Backend.LabSem.State width C F) : Flapjack.Compiler.Backend.LabSem.State width C F :=
  {s with memDomain := fun address => s.memDomain address && Flapjack.holByteAligned address}

/-- The complete original eighteen unchanged fields, in source order. -/
@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "align_dm_const"
  (words_as_type_indexed_bitvec)]
theorem alignDmConst {width : Nat} [NeZero width] {C F : Type} (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    (alignDm s).clock = s.clock ∧
    (alignDm s).pc = s.pc ∧
    (alignDm s).code = s.code ∧
    (alignDm s).memory = s.memory ∧
    (alignDm s).sharedMemDomain = s.sharedMemDomain ∧
    (alignDm s).be = s.be ∧
    (alignDm s).lenReg = s.lenReg ∧
    (alignDm s).linkReg = s.linkReg ∧
    (alignDm s).ptrReg = s.ptrReg ∧
    (alignDm s).ptr2Reg = s.ptr2Reg ∧
    (alignDm s).len2Reg = s.len2Reg ∧
    (alignDm s).ioRegs = s.ioRegs ∧
    (alignDm s).ioFpRegs = s.ioFpRegs ∧
    (alignDm s).codeBuffer = s.codeBuffer ∧
    (alignDm s).compile = s.compile ∧
    (alignDm s).compileOracle = s.compileOracle ∧
    (alignDm s).ffi = s.ffi ∧
    (alignDm s).failed = s.failed := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "align_dm_with_clock"
  (words_as_type_indexed_bitvec)]
theorem alignDmWithClock {width : Nat} [NeZero width] {C F : Type} (s : Flapjack.Compiler.Backend.LabSem.State width C F) (k : Nat) :
    alignDm {s with clock := k} = {alignDm s with clock := k} := rfl

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "align_sdm_def"
  (words_as_type_indexed_bitvec)]
noncomputable def alignSdm {width : Nat} [NeZero width] {C F : Type} (s : Flapjack.Compiler.Backend.LabSem.State width C F) : Flapjack.Compiler.Backend.LabSem.State width C F :=
  {s with sharedMemDomain := fun address => s.sharedMemDomain address && Flapjack.holByteAligned address}

/-- The complete original eighteen unchanged fields, in source order. -/
@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "align_sdm_const"
  (words_as_type_indexed_bitvec)]
theorem alignSdmConst {width : Nat} [NeZero width] {C F : Type} (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    (alignSdm s).clock = s.clock ∧
    (alignSdm s).pc = s.pc ∧
    (alignSdm s).code = s.code ∧
    (alignSdm s).memory = s.memory ∧
    (alignSdm s).memDomain = s.memDomain ∧
    (alignSdm s).be = s.be ∧
    (alignSdm s).lenReg = s.lenReg ∧
    (alignSdm s).linkReg = s.linkReg ∧
    (alignSdm s).ptrReg = s.ptrReg ∧
    (alignSdm s).ptr2Reg = s.ptr2Reg ∧
    (alignSdm s).len2Reg = s.len2Reg ∧
    (alignSdm s).ioRegs = s.ioRegs ∧
    (alignSdm s).ioFpRegs = s.ioFpRegs ∧
    (alignSdm s).codeBuffer = s.codeBuffer ∧
    (alignSdm s).compile = s.compile ∧
    (alignSdm s).compileOracle = s.compileOracle ∧
    (alignSdm s).ffi = s.ffi ∧
    (alignSdm s).failed = s.failed := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "align_sdm_with_clock"
  (words_as_type_indexed_bitvec)]
theorem alignSdmWithClock {width : Nat} [NeZero width] {C F : Type} (s : Flapjack.Compiler.Backend.LabSem.State width C F) (k : Nat) :
    alignSdm {s with clock := k} = {alignSdm s with clock := k} := rfl

/-- `align_dm` (`labPropsScript.sml:441-444`) over the `LOG2 0` parametric byte
    alignment: the memory domain keeps only the addresses that are byte aligned
    under the shared `log2Zero` value. -/
def alignDmLog2Zero {width : Nat} [NeZero width] {C F : Type} (log2Zero : Nat)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) :
    Flapjack.Compiler.Backend.LabSem.State width C F :=
  {s with memDomain := fun address =>
    s.memDomain address && Flapjack.holByteAlignedLog2Zero log2Zero address}

/-- The `align_dm` domain is byte aligned under the shared `log2Zero` value at
    every address the parametric memory operations consult (HOL
    `aligned_align`, `alignmentScript.sml:47-51`).  Untagged infrastructure. -/
theorem alignDmLog2Zero_memDomain_byteAlign {width : Nat} [NeZero width]
    {C F : Type} (log2Zero : Nat)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) (address : BitVec width) :
    (alignDmLog2Zero log2Zero s).memDomain (Flapjack.holByteAlignLog2Zero log2Zero address)
      = s.memDomain (Flapjack.holByteAlignLog2Zero log2Zero address) := by
  simp [alignDmLog2Zero, Flapjack.holByteAlignedLog2Zero, Flapjack.holByteAlignLog2Zero,
    Flapjack.holAligned_align]

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "mem_load_32_align_dm"
  (words_as_type_indexed_bitvec)]
theorem memLoad32_alignDm {width : Nat} [NeZero width] {C F : Type} (log2Zero : Nat)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) (be : Bool) (x : BitVec width)
    (y : BitVec 32)
    (h : Flapjack.memLoad32ExactLog2Zero log2Zero s.memory s.memDomain be x = some y) :
    Flapjack.memLoad32ExactLog2Zero log2Zero s.memory (alignDmLog2Zero log2Zero s).memDomain
      be x = some y := by
  simp only [Flapjack.memLoad32ExactLog2Zero, alignDmLog2Zero_memDomain_byteAlign] at h ⊢
  exact h

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "mem_load_byte_aux_align_dm"
  (words_as_type_indexed_bitvec)]
theorem memLoadByteAux_alignDm {width : Nat} [NeZero width] {C F : Type} (log2Zero : Nat)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) (be : Bool) (x : BitVec width)
    (y : BitVec 8)
    (h : Flapjack.memLoadByteAuxExactLog2Zero log2Zero s.memory s.memDomain be x
      = some y) :
    Flapjack.memLoadByteAuxExactLog2Zero log2Zero s.memory
      (alignDmLog2Zero log2Zero s).memDomain be x = some y := by
  simp only [Flapjack.memLoadByteAuxExactLog2Zero, alignDmLog2Zero_memDomain_byteAlign] at h ⊢
  exact h

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "mem_store_32_align_dm"
  (words_as_type_indexed_bitvec)]
theorem memStore32_alignDm {width : Nat} [NeZero width] {C F : Type} (log2Zero : Nat)
    (memory : BitVec width → Flapjack.WordLocW width)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) (be : Bool) (x : BitVec width)
    (c : BitVec 32) (y : BitVec width → Flapjack.WordLocW width)
    (h : Flapjack.memStore32ExactLog2Zero log2Zero memory s.memDomain be x c = some y) :
    Flapjack.memStore32ExactLog2Zero log2Zero memory (alignDmLog2Zero log2Zero s).memDomain
      be x c = some y := by
  simp only [Flapjack.memStore32ExactLog2Zero, alignDmLog2Zero_memDomain_byteAlign] at h ⊢
  exact h

@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "mem_store_byte_aux_align_dm"
  (words_as_type_indexed_bitvec)]
theorem memStoreByteAux_alignDm {width : Nat} [NeZero width] {C F : Type}
    (log2Zero : Nat)
    (memory : BitVec width → Flapjack.WordLocW width)
    (s : Flapjack.Compiler.Backend.LabSem.State width C F) (be : Bool) (x : BitVec width)
    (c : BitVec 8) (y : BitVec width → Flapjack.WordLocW width)
    (h : Flapjack.memStoreByteAuxExactLog2Zero log2Zero memory s.memDomain be x c = some y) :
    Flapjack.memStoreByteAuxExactLog2Zero log2Zero memory
      (alignDmLog2Zero log2Zero s).memDomain be x c = some y := by
  simp only [Flapjack.memStoreByteAuxExactLog2Zero, alignDmLog2Zero_memDomain_byteAlign]
    at h ⊢
  exact h

end Flapjack.Compiler.Backend.LabProps
