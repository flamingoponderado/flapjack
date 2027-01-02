module

public import Flapjack.RiscV.NativeSource
public import Flapjack.RiscV.ArtifactFormat
public import Flapjack.RiscV.LabToTargetRoute

@[expose] public section

/-! Rendering the parser-backed native whole compiler result as CLI output.

CakeML's Pancake driver (`compilerScript.sml` `compile_pancake_64`) exports the result of
`pan_to_target$compile_prog` with `export_riscv` (`riscv_export` with `ret = F` by default):
the FFI names `ffinames_to_string_list c.lab_conf.ffi_names`, the code bytes, the bitmap
words and `c.symbols`. Source inspection suggests `compile_prog` computes the same code and bitmaps as
`compile_prog_max` (`from_word` on Pancake's `perf_calls = F` configuration is
`compile_prog_max`'s word-to-stack and `from_stack`); it differs only in the names it
gives `from_lab`, which become `c.symbols`, and in configuration fields the exporter does not
print; no theorem here proves that comparison with tagged `compileProgHOL`.
The native whole tuple's configuration already carries `c.symbols`: the pipeline
passes `compile_prog`'s names table to `from_lab`, so the renderers read
`config.symbols` instead of recomputing it. Flapjack driver infrastructure; no
separate HOL declaration. -/

namespace Flapjack.RiscV.NativeCLI
open Flapjack Flapjack.Pancake.PanLang Flapjack.Basis.Pure.MlString
open Flapjack.Compiler.Backend

/-- The exported symbols `from_lab` would record with that names table
(`attach_bitmaps`: `lookup_any n names «NOTFOUND»` over `sec_pos_len`). -/
def exportSymbols (names : Spt MlString) (config : Backend.Config) :
    List (MlString × Nat × Nat) :=
  config.labConf.secPosLen.map fun (name, position, length) =>
    (lookupAny name names (ofString "NOTFOUND"), position, length)

/-- `export$escape_sym_char` (`exportScript.sml:170-175`) on a character code. -/
def escapeSymChar (c : Char) : String :=
  let code := c.toNat
  if (0x61 ≤ code ∧ code ≤ 0x7A) ∨ (0x41 ≤ code ∧ code ≤ 0x5A) ∨
      (0x30 ≤ code ∧ code ≤ 0x39) ∨ code = 0x5F then
    String.singleton c
  else "$" ++ toString code ++ "_"

/-- `get_sym_labels` then `emit_symbols` (`exportScript.sml:177-200`): one `makesym` line
per symbol, labelled `cml_<escaped name>_<index>`. -/
def symbolLines (symbols : List (MlString × Nat × Nat)) : List String :=
  symbols.zipIdx.map fun ((name, start, length), index) =>
    let label := "cml_" ++ String.join ((toStringOfBytes name).toList.map escapeSymChar) ++
      "_" ++ toString index
    s!"    makesym({label}, {start}, {length})"

/-- The Pancake assembly frame for a compiled tuple.  The configuration already
carries the real symbol table (`config.symbols`). -/
def assembly (bytes : List (BitVec 8)) (bitmaps : List (BitVec 64))
    (config : Backend.Config) : String :=
  RiscV.pancakeAssemblyFrame
    ((Backend.ffinamesToStringList (config.labConf.ffiNames.getD [])).map toStringOfBytes)
    bytes (bitmaps.map BitVec.toNat)
    (symbolLines config.symbols)

def hexDigit (value : Nat) : Char :=
  if value < 10 then
    Char.ofNat ('0'.toNat + value)
  else
    Char.ofNat ('a'.toNat + value - 10)

def hexByte (value : BitVec 8) : String :=
  let n := value.toNat
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

/-- Lowercase hexadecimal bytes separated by single spaces. -/
def hexBytes (values : List (BitVec 8)) : String :=
  String.intercalate " " (values.map hexByte)

/-- CLI output modes. -/
inductive Format where
  | assembly
  | hex
  | sections
  deriving DecidableEq

/-- The rendered standard output for a compiled tuple. -/
def render (format : Format) (bytes : List (BitVec 8))
    (bitmaps : List (BitVec 64)) (config : Backend.Config) : String :=
  match format with
  | .assembly => assembly bytes bitmaps config
  | .hex => hexBytes bytes ++ "\n"
  | .sections =>
      String.join ((RiscV.sectionsOfSymbols (width := 64) bytes config.labConf.secPosLen).map
        fun entry => s!"{entry.label} {entry.address.toNat} " ++ hexBytes entry.bytes ++ "\n")

/-- The whole native CLI run on source text: the warnings and standard output, or the error
message. The warnings are those of the static check, then the failed premises of the
correctness theorem. Parse and static errors and backend failure are errors. -/
def output (format : Format) (source : String) : Except String (List String × String) :=
  match RiscV.NativeSource.compile source with
  | .error error => .error (sourceRiscVImageErrorDescription error)
  | .ok out =>
      match out.artifact with
      | none => .error "native backend compilation failed"
      | some (bytes, bitmaps, config) =>
          .ok (out.warnings.map (fun warning => s!"{repr warning}") ++
              out.failedPremises.map Pancake.PanToTarget.SourcePremise.warning,
            render format bytes bitmaps config)

/-- Adapter projection: a successful native CLI run comes from a successful
`NativeSource.compile` whose whole tuple is compiled, and its output is that tuple's
rendering. `--hex` prints `hexBytes bytes`; this theorem does not prove the
assembly renderer emits those bytes or establishes installation premises
(Flapjack infrastructure). -/
theorem output_ok {format : Format} {source : String} {warnings : List String} {text : String}
    (succeeded : output format source = .ok (warnings, text)) :
    ∃ (out : RiscV.NativeSource.Output) (bytes : List (BitVec 8)) (bitmaps : List (BitVec 64))
        (config : Backend.Config),
      RiscV.NativeSource.compile source = .ok out ∧
      out.artifact = some (bytes, bitmaps, config) ∧
      text = render format bytes bitmaps config ∧
      warnings = out.warnings.map (fun warning => s!"{repr warning}") ++
        out.failedPremises.map Pancake.PanToTarget.SourcePremise.warning := by
  unfold output at succeeded
  split at succeeded
  · simp at succeeded
  · rename_i out compiled
    split at succeeded
    · simp at succeeded
    · rename_i bytes bitmaps config result
      simp only [Except.ok.injEq, Prod.mk.injEq] at succeeded
      exact ⟨out, bytes, bitmaps, config, compiled, result, succeeded.2.symm,
        succeeded.1.symm⟩

end Flapjack.RiscV.NativeCLI
