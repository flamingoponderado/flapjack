module

public import Flapjack.Compiler.Backend.SourceToFlat.Config
public import Flapjack.Compiler.Backend.ClosToBvl.Config
public import Flapjack.Compiler.Backend.BvlToBvi.Config
public import Flapjack.Compiler.Backend.DataToWord.Config
public import Flapjack.Compiler.Backend.WordToWord.Config
public import Flapjack.Compiler.Backend.WordToWord.Compile
public import Flapjack.Compiler.Backend.WordToStack.NativeConfig
public import Flapjack.Compiler.Backend.WordToStack.NativeTopCompile
public import Flapjack.Compiler.Backend.DataToWord.MaxHeapLimit
public import Flapjack.Compiler.Backend.StackToLab.Compile
public import Flapjack.Compiler.Backend.LabToTarget.Compile
public import Flapjack.Compiler.Backend.LabToTarget.Diagnostics
public import Flapjack.Compiler.Backend.PresLang.Config
public import Flapjack.Misc.LookupAny

@[expose] public section

namespace Flapjack.Compiler.Backend.Backend
open Flapjack Flapjack.Basis.Pure.MlString
open Flapjack.Compiler.Encoders.Asm

/-- Complete original backend configuration. Every retained frontend/backend
field uses its reviewed concrete carrier; symbols and exported names are native
byte-backed MlStrings and all source lists and sptrees retain their constructors.
This datatype carries no type-indexed word or arbitrary placeholder field. -/
@[hol "cakeml/compiler/backend/backendScript.sml" "config"]
structure Config where
  sourceConf : SourceToFlat.Config
  closConf : ClosToBvl.Config
  bvlConf : BvlToBvi.Config
  dataConf : DataToWord.Config
  wordToWordConf : WordToWord.Config
  wordConf : WordToStack.Native.Config
  stackConf : StackToLab.Config
  labConf : LabToTarget.Config
  symbols : List (MlString × Nat × Nat)
  tapConf : PresLang.TapConfig
  exported : List MlString

/-- Set the data compiler's floating-point capabilities from the target
assembler configuration. -/
@[hol "cakeml/compiler/backend/backendScript.sml" "ensure_fp_conf_ok_def"
  (words_as_type_indexed_bitvec)]
def ensureFpConfOk {width : Nat} [NeZero width]
    (asm : Flapjack.Compiler.Encoders.Asm.AsmConfigExact width)
    (config : Flapjack.Compiler.Backend.DataToWord.Config) : Flapjack.Compiler.Backend.DataToWord.Config :=
  { config with
    hasFpOps := decide (1 < asm.fpRegCount)
    hasFpTern := decide (asm.isa = .armv7 ∧ 2 < asm.fpRegCount) }

/-- The complete source attachment operation. HOL independently quantifies the
byte and bitmap payload types: neither payload is inspected. Only labConf and
symbols are updated, preserving every other configuration field. Missing names
use the original literal NOTFOUND through the reviewed lookup_any operation. -/
@[hol "cakeml/compiler/backend/backendScript.sml" "attach_bitmaps_def"]
def attachBitmaps {Bytes Bitmaps : Type} (names : Spt MlString)
    (config : Config) (bitmaps : Bitmaps) :
    Option (Bytes × LabToTarget.Config) → Option (Bytes × Bitmaps × Config)
  | none => none
  | some (bytes, updatedLab) =>
      some (bytes, bitmaps, { config with
        labConf := updatedLab
        symbols := updatedLab.secPosLen.map fun (name, position, length) =>
          (lookupAny name names (ofString "NOTFOUND"), position, length) })

/-- Original lower laboratory pipeline. The bitmap payload is independently
polymorphic in HOL and remains arbitrary here; compilation errors are retained. -/
@[hol "cakeml/compiler/backend/backendScript.sml" "from_lab_def"
  (words_as_type_indexed_bitvec)]
def fromLab {width : Nat} [NeZero width] {Bitmaps : Type}
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config) (names : Spt MlString)
    (program : LabSem.LabProgHOL width) (bitmaps : Bitmaps) :
    Option (List (BitVec 8) × Bitmaps × Flapjack.Compiler.Backend.Backend.Config) :=
  attachBitmaps names config bitmaps
    (LabToTarget.compile asmConf config.labConf program)

/-- Original stack pipeline, including saturating heap/register subtraction,
both native address offsets, and the independently quantified bitmap payload. -/
@[hol "cakeml/compiler/backend/backendScript.sml" "from_stack_def"
  (words_as_type_indexed_bitvec)]
def fromStack {width : Nat} [NeZero width] {Bitmaps : Type}
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config) (names : Spt MlString)
    (program : List (Nat × StackLang.HolProg width)) (bitmaps : Bitmaps) :
    Option (List (BitVec 8) × Bitmaps × Flapjack.Compiler.Backend.Backend.Config) :=
  let program := StackToLab.compile config.stackConf config.dataConf
    (2 * DataToWord.maxHeapLimit width config.dataConf - 1)
    (asmConf.regCount - (asmConf.avoidRegs.length + 3)) asmConf.addrOffset program
  fromLab asmConf config names program bitmaps

/-- Flapjack-only located sibling of `from_lab_def`: the reviewed
`attach_bitmaps` result on success, a structured lab-to-target failure
otherwise. -/
def fromLabWithReason {width : Nat} [NeZero width] {Bitmaps : Type}
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (names : Spt MlString) (program : LabSem.LabProgHOL width) (bitmaps : Bitmaps) :
    Except LabToTarget.LabLoweringFailure
      (List (BitVec 8) × Bitmaps × Flapjack.Compiler.Backend.Backend.Config) :=
  match LabToTarget.compileWithReason asmConf config.labConf program with
  | .error failure => .error failure
  | .ok (bytes, updatedLab) =>
      .ok (bytes, bitmaps, { config with
        labConf := updatedLab
        symbols := updatedLab.secPosLen.map fun (name, position, length) =>
          (lookupAny name names (ofString "NOTFOUND"), position, length) })

/-- The located `from_lab` sibling succeeds exactly when `from_lab_def`
succeeds, with the same tuple; proved from the definition. -/
theorem fromLabWithReason_toOption {width : Nat} [NeZero width] {Bitmaps : Type}
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (names : Spt MlString) (program : LabSem.LabProgHOL width) (bitmaps : Bitmaps) :
    (fromLabWithReason asmConf config names program bitmaps).toOption
      = fromLab asmConf config names program bitmaps := by
  unfold fromLabWithReason fromLab LabToTarget.compileWithReason
  cases h : LabToTarget.compile asmConf config.labConf program with
  | none =>
      simp [attachBitmaps]
      rfl
  | some result =>
      simp [attachBitmaps]
      cases result with
      | mk bytes updatedLab => rfl

/-- Flapjack-only located sibling of `from_stack_def`: the reviewed stack pass
followed by `fromLabWithReason`. -/
def fromStackWithReason {width : Nat} [NeZero width] {Bitmaps : Type}
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (names : Spt MlString) (program : List (Nat × StackLang.HolProg width))
    (bitmaps : Bitmaps) :
    Except LabToTarget.LabLoweringFailure
      (List (BitVec 8) × Bitmaps × Flapjack.Compiler.Backend.Backend.Config) :=
  let program := StackToLab.compile config.stackConf config.dataConf
    (2 * DataToWord.maxHeapLimit width config.dataConf - 1)
    (asmConf.regCount - (asmConf.avoidRegs.length + 3)) asmConf.addrOffset program
  fromLabWithReason asmConf config names program bitmaps

/-- The located `from_stack` sibling succeeds exactly when `from_stack_def`
succeeds, with the same tuple; proved from the definition. -/
theorem fromStackWithReason_toOption {width : Nat} [NeZero width] {Bitmaps : Type}
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (names : Spt MlString) (program : List (Nat × StackLang.HolProg width))
    (bitmaps : Bitmaps) :
    (fromStackWithReason asmConf config names program bitmaps).toOption
      = fromStack asmConf config names program bitmaps := by
  unfold fromStackWithReason fromStack
  exact fromLabWithReason_toOption asmConf config names _ bitmaps

/-- Original `attach_bitmaps_SOME` (`backendProofScript.sml:368`): a successful
    attachment exposes the lab configuration it came from. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "attach_bitmaps_SOME"]
theorem attachBitmapsSome {Bytes Bitmaps : Type} (names : Spt MlString)
    (config : Flapjack.Compiler.Backend.Backend.Config) (bitmaps : Bitmaps)
    (input : Option (Bytes × LabToTarget.Config))
    (result : Bytes × Bitmaps × Flapjack.Compiler.Backend.Backend.Config)
    (same : attachBitmaps names config bitmaps input = some result) :
    ∃ bytes c', input = some (bytes, c') ∧
      result = (bytes, bitmaps, { config with
        labConf := c'
        symbols := c'.secPosLen.map fun (name, position, length) =>
          (lookupAny name names (ofString "NOTFOUND"), position, length) }) := by
  cases input with
  | none => simp [attachBitmaps] at same
  | some pair =>
      obtain ⟨bytes, c'⟩ := pair
      simp only [attachBitmaps, Option.some.injEq] at same
      exact ⟨bytes, c', rfl, same.symm⟩

/-- Original `from_lab_conf_EX` (`backendProofScript.sml:684`): a successful
    lab pipeline returns the configuration with the compiled lab settings. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "from_lab_conf_EX"
  (words_as_type_indexed_bitvec)]
theorem fromLabConfEx {width : Nat} [NeZero width] {Bitmaps : Type}
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (names : Spt MlString) (program : LabSem.LabProgHOL width) (bitmaps : Bitmaps)
    (bytes : List (BitVec 8)) (bitmap : Bitmaps)
    (updated : Flapjack.Compiler.Backend.Backend.Config)
    (same : fromLab asmConf config names program bitmaps = some (bytes, bitmap, updated)) :
    ∃ lc, updated = { config with
      labConf := lc
      symbols := lc.secPosLen.map fun (name, position, length) =>
        (lookupAny name names (ofString "NOTFOUND"), position, length) } := by
  unfold fromLab attachBitmaps at same
  cases h : LabToTarget.compile asmConf config.labConf program with
  | none => simp [h] at same
  | some compiled =>
      obtain ⟨labBytes, lc⟩ := compiled
      simp only [h, Option.some.injEq] at same
      have rest := (Prod.mk.inj same).2
      exact ⟨lc, (Prod.mk.inj rest).2.symm⟩

/-- Original `from_stack_conf_EX` (`backendProofScript.sml:676`): a successful
    stack pipeline has a lab program producing the same result. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "from_stack_conf_EX"
  (words_as_type_indexed_bitvec)]
theorem fromStackConfEx {width : Nat} [NeZero width] {Bitmaps : Type}
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (names : Spt MlString) (program : List (Nat × StackLang.HolProg width)) (bitmaps : Bitmaps)
    (v : Option (List (BitVec 8) × Bitmaps × Flapjack.Compiler.Backend.Backend.Config))
    (same : fromStack asmConf config names program bitmaps = v) :
    ∃ p, fromLab asmConf config names p bitmaps = v := by
  unfold fromStack at same
  exact ⟨_, same⟩

/-- Original word pipeline. The frame-size tuple component is retained as
`_frames`, although HOL does not use it in this definition. Only wordConf is
updated before the complete stack/laboratory pipeline; no success premise is
introduced. The bitmap result here is specifically a list of native words. -/
@[hol "cakeml/compiler/backend/backendScript.sml" "from_word_def"
  (words_as_type_indexed_bitvec)]
def fromWord {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config) (names : Spt MlString)
    (program : List (Nat × Nat × WordLangProgHOL (BitVec width))) :
    Option (List (BitVec 8) × List (BitVec width) × Flapjack.Compiler.Backend.Backend.Config) :=
  let (bitmaps, wordConf, _frames, program) :=
    WordToStack.Native.compileNative asmConf config.stackConf.perfCalls program
  let config := { config with wordConf := wordConf }
  fromStack asmConf config names program bitmaps

/-- Original complete word optimisation and lower-backend composition. Retain
both actual WordToWord outputs, update only its colouring oracle, and pass the
transformed program to fromWord. This source-shaped definition is proof-side;
executed pipeline routing and machine-semantics correctness remain separate. -/
@[hol "cakeml/compiler/backend/backendScript.sml" "from_word_0_def"
  (words_as_type_indexed_bitvec)]
noncomputable def fromWord0 {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (names : Spt MlString) (program : List (Nat × Nat × WordLangProgHOL (BitVec width))) :
    Option (List (BitVec 8) × List (BitVec width) × Flapjack.Compiler.Backend.Backend.Config) :=
  let (col, program) := WordToWord.compile config.wordToWordConf asmConf program
  let config := { config with wordToWordConf := { config.wordToWordConf with colOracle := col } }
  fromWord asmConf config names program

/-- Original `from_word_conf_EX` (`backendProofScript.sml:664`): a successful
    word pipeline has a stack program and bitmap list producing the same result
    under the compiled word configuration. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "from_word_conf_EX"
  (words_as_type_indexed_bitvec)]
theorem fromWordConfEx {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (names : Spt MlString)
    (program : List (Nat × Nat × WordLangProgHOL (BitVec width)))
    (v : Option (List (BitVec 8) × List (BitVec width) × Flapjack.Compiler.Backend.Backend.Config))
    (same : fromWord asmConf config names program = v) :
    ∃ wc p bm, fromStack asmConf { config with wordConf := wc } names p bm = v := by
  unfold fromWord at same
  exact ⟨_, _, _, same⟩

/-- Exact HOL `ffinames_to_string_list_def` (`backendScript.sml:675-681`): the external-call
FFI names in order, dropping shared-memory entries. -/
@[hol "cakeml/compiler/backend/backendScript.sml" "ffinames_to_string_list_def"]
def ffinamesToStringList : List HolFfiName → List MlString
  | [] => []
  | .extCall s :: rest => s :: ffinamesToStringList rest
  | .sharedMem _ :: rest => ffinamesToStringList rest

/-- Original `ZIP_MAP_MAP` (source-local): zipping two maps of the same list is
    the map of pairs. -/
@[hol "cakeml/compiler/backend/backendScript.sml" "ZIP_MAP_MAP"]
theorem zipMapMap {α β γ : Type} (f : α → β) (g : α → γ) (xs : List α) :
    List.zip (List.map f xs) (List.map g xs) = List.map (fun x => (f x, g x)) xs := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [ih]

end Flapjack.Compiler.Backend.Backend
