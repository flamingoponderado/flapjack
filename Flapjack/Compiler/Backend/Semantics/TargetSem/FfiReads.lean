module

public import Flapjack.Misc.SetCoe
public import Flapjack.Compiler.Backend.Semantics.TargetSem.Machine
public import Flapjack.Misc.Words.ReadBytearrayAllWords
public import Flapjack.Pancake.Semantics.LoopSem

@[expose] public section

/-
Counterpart of `cakeml/compiler/backend/semantics/targetSemScript.sml` FFI read
prerequisites.  These are the exact `read_ffi_bytearray_def` and
`read_ffi_bytearrays_def` definitions used by `start_pc_ok` /
`ffi_interfer_ok`.
-/

namespace Flapjack

open Flapjack.Compiler.Encoders.Asm
open Flapjack.Misc.Words

/-- Exact HOL `read_ffi_bytearray_def`
    (`cakeml/compiler/backend/semantics/targetSemScript.sml:60-68`): read
    `w2n (target.get_reg ms len_reg)` bytes from `target.get_reg ms ptr_reg`,
    restricted to the program addresses.  HOL `'a word` renders as
    `BitVec width` and `word8` as `BitVec 8`, so the words qualifier applies. -/
@[hol "cakeml/compiler/backend/semantics/targetSemScript.sml" "read_ffi_bytearray_def"
  (words_as_type_indexed_bitvec)]
noncomputable def readFfiBytearrayHOL {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ptrReg lenReg : Nat) (ms : state) :
    Option (List (BitVec 8)) :=
  open Classical in
  readBytearrayWordHOL (byteWidth := 8) (mc.target.getReg ms ptrReg)
    (mc.target.getReg ms lenReg).toNat
    (fun address =>
      if mc.progAddresses address then some (mc.target.getByte ms address) else none)

/-- Exact HOL `read_ffi_bytearrays_def`
    (`cakeml/compiler/backend/semantics/targetSemScript.sml:70-74`): the pair of
    the first and second FFI read. -/
@[hol "cakeml/compiler/backend/semantics/targetSemScript.sml" "read_ffi_bytearrays_def"
  (words_as_type_indexed_bitvec)]
noncomputable def readFfiBytearraysHOL {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state) :
    Option (List (BitVec 8)) × Option (List (BitVec 8)) :=
  (readFfiBytearrayHOL mc mc.ptrReg mc.lenReg ms,
    readFfiBytearrayHOL mc mc.ptr2Reg mc.len2Reg ms)

/-- Original `read_ffi_bytearray_IMP_SUBSET_prog_addresses`: a successful
    program-restricted byte read only touches program addresses. HOL proves it
    by `Induct_on n` over `read_bytearray_def` and `all_words_def`; Lean reuses
    the reviewed `readBytearrayImpMemSome` and
    `readBytearrayGenericHOL_length` instead (about 2x its 12 lines). -/
@[hol "cakeml/compiler/backend/semantics/targetPropsScript.sml"
  "read_ffi_bytearray_IMP_SUBSET_prog_addresses"
  (words_as_type_indexed_bitvec)]
theorem readFfiBytearray_subsetProgAddresses {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (a l : Nat) (ms : state)
    (bytes : List (BitVec 8))
    (h : readFfiBytearrayHOL mc a l ms = some bytes) :
    allWords (mc.target.getReg ms a) bytes.length ⊆ mc.progAddresses := by
  classical
  intro k hk
  have hread : readBytearrayGenericHOL (mc.target.getReg ms a)
      (mc.target.getReg ms l).toNat
      (fun address => if mc.progAddresses address then
        some (mc.target.getByte ms address) else none) = some bytes := by
    simpa only [readFfiBytearrayHOL, readBytearrayWordHOL] using h
  have hlen : bytes.length = (mc.target.getReg ms l).toNat :=
    readBytearrayGenericHOL_length _ _ _ bytes hread
  have hmem := readBytearrayImpMemSome (mc.target.getReg ms a)
    (mc.target.getReg ms l).toNat
    (fun address => if mc.progAddresses address then
      some (mc.target.getByte ms address) else none) bytes hread
  rw [hlen] at hk
  have hsome := hmem k hk
  by_cases hp : mc.progAddresses k
  · exact hp
  · simp [hp] at hsome

end Flapjack
