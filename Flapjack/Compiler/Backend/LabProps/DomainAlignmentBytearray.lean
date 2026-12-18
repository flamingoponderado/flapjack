module

public import Flapjack.Compiler.Backend.LabProps.DomainAlignment
public import Flapjack.Pancake.Semantics.LoopSem

@[expose] public section

/-!
# Bytearray reads and writes under the parametric `LOG2 0` model

Counterparts of `read_bytearray_mem_load_byte_aux_align_dm`
(`labPropsScript.sml:758`) and `write_bytearray_align_dm`
(`labPropsScript.sml:774`): the byte array read/written through the aligned
memory domain is the same as through the original domain, because the domain
test is only ever performed at the *aligned* address, where the aligned domain
agrees with the original one.

HOL's `byte_align`/`byte_aligned` at `dimindex DIV 8 = 0` depend on the
unconstrained `LOG2 0`.  These declarations keep that single value as the
explicit `log2Zero` parameter, used on both sides, so no `8 <= width`
hypothesis is needed and the production `riscvByteAlignHOL` is unchanged; at
widths of at least 8 the parametric statements specialise to production.
`readBytearrayGenericHOL` is the tagged `read_bytearray_def` rendering and
`writeBytearrayExactLog2Zero` is untagged infrastructure (the tagged production
rendering is `writeBytearrayExact`).
-/

namespace Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Backend.LabSem

/-- HOL `wordSem$write_bytearray_def` over the parametric `LOG2 0` model: the
    tail is written first, then the head byte is stored through
    `memStoreByteAuxExactLog2Zero`, and a failed store returns the original
    memory. -/
noncomputable def writeBytearrayExactLog2Zero {width : Nat} [NeZero width]
    (log2Zero : Nat) (address : BitVec width) (bytes : List (BitVec 8))
    (memory : BitVec width → WordLocW width) (domain : BitVec width → Bool)
    (bigEndian : Bool) : BitVec width → WordLocW width :=
  match bytes with
  | [] => memory
  | b :: bs =>
      match memStoreByteAuxExactLog2Zero log2Zero
          (writeBytearrayExactLog2Zero log2Zero (address + 1) bs memory domain bigEndian)
          domain bigEndian address b with
      | some m => m
      | none => memory

/-- The parametric byte reader and the parametric byte store only consult the
    domain at the aligned address, where `align_dm` keeps it unchanged. -/
private theorem memLoadByteAux_alignDm_pointwise {width : Nat} [NeZero width]
    {C F : Type} (log2Zero : Nat) (s : LabSem.State width C F)
    (memory : BitVec width → WordLocW width) (address : BitVec width) :
    memLoadByteAuxExactLog2Zero log2Zero memory (alignDmLog2Zero log2Zero s).memDomain
        s.be address =
      memLoadByteAuxExactLog2Zero log2Zero memory s.memDomain s.be address := by
  simp only [Flapjack.memLoadByteAuxExactLog2Zero]
  rw [alignDmLog2Zero_memDomain_byteAlign]

/-- The parametric byte store agrees at the aligned address in the same way. -/
private theorem memStoreByteAux_alignDm_pointwise {width : Nat} [NeZero width]
    {C F : Type} (log2Zero : Nat) (s : LabSem.State width C F)
    (memory : BitVec width → WordLocW width) (address : BitVec width) (byte : BitVec 8) :
    memStoreByteAuxExactLog2Zero log2Zero memory (alignDmLog2Zero log2Zero s).memDomain
        s.be address byte =
      memStoreByteAuxExactLog2Zero log2Zero memory s.memDomain s.be address byte := by
  simp only [Flapjack.memStoreByteAuxExactLog2Zero]
  rw [alignDmLog2Zero_memDomain_byteAlign]

/-- HOL `read_bytearray_mem_load_byte_aux_align_dm` (`labPropsScript.sml:758`):
    reading through the aligned domain is the same as through the original one. -/
@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml"
  "read_bytearray_mem_load_byte_aux_align_dm" 758
  (words_as_type_indexed_bitvec)]
theorem readBytearray_memLoadByteAux_alignDm {width : Nat} [NeZero width] {C F : Type}
    (log2Zero : Nat) (y : Nat) (x : BitVec width) (s : LabSem.State width C F) :
    readBytearrayGenericHOL x y (memLoadByteAuxExactLog2Zero log2Zero s.memory
        (alignDmLog2Zero log2Zero s).memDomain s.be) =
      readBytearrayGenericHOL x y (memLoadByteAuxExactLog2Zero log2Zero s.memory
        s.memDomain s.be) := by
  induction y generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [readBytearrayGenericHOL]
    simp only [memLoadByteAux_alignDm_pointwise]
    rw [ih (x + 1)]

/-- HOL `write_bytearray_align_dm` (`labPropsScript.sml:774`): writing through
    the aligned domain is the same as through the original one. -/
@[hol "cakeml/compiler/backend/semantics/labPropsScript.sml" "write_bytearray_align_dm" 774
  (words_as_type_indexed_bitvec)]
theorem writeBytearray_alignDm {width : Nat} [NeZero width] {C F : Type}
    (log2Zero : Nat) (y : List (BitVec 8)) (x : BitVec width)
    (s : LabSem.State width C F) :
    writeBytearrayExactLog2Zero log2Zero x y s.memory
        (alignDmLog2Zero log2Zero s).memDomain s.be =
      writeBytearrayExactLog2Zero log2Zero x y s.memory s.memDomain s.be := by
  induction y generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeBytearrayExactLog2Zero]
    rw [ih (x + 1)]
    simp only [memStoreByteAux_alignDm_pointwise]

end Flapjack.Compiler.Backend.LabProps
