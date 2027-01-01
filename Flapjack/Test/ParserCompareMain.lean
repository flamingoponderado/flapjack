import Flapjack.Parser
import Flapjack.Pancake.Parser.PanPtreeConversion.Executable
import Flapjack.Pancake.PanLang
import Flapjack.Pancake.PanStatic
import Flapjack.Pancake.PanToTarget
import Flapjack.Pancake.Proofs.PanToTarget.ExecutableCompileDefinitions
import Flapjack.RiscV.NativeSource
import Flapjack.RiscV.NativeCLIAdapter
import Flapjack.RiscV.PipelineDiagnostics
import Flapjack.Arm8.NativeSource
import Flapjack.Arm8.NativeCLIAdapter
import Flapjack.X64.NativeSource
import Flapjack.X64.NativeCLIAdapter
import Flapjack.Compiler.Backend.RiscVConfig.Executable
import Flapjack.Compiler.Backend.Arm8Config.BackendConfig
import Flapjack.Compiler.Backend.X64Config.BackendConfig
import Flapjack.Compiler.Encoders.RiscV.Unsupported
import Flapjack.Compiler.Encoders.Arm8.Configuration
import Flapjack.Compiler.Encoders.X64.Target

@[expose] public section

namespace ParserCompareMain

open Flapjack
open Flapjack.Pancake.PanLang

private def byteArrayHolChars (input : ByteArray) : List (BitVec 8) :=
  input.data.toList.map (fun b => BitVec.ofNat 8 b.toNat)

private def hexDigitChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def hexOfString (s : String) : String :=
  String.join (s.toUTF8.toList.map fun b =>
    let n := b.toNat
    String.ofList [hexDigitChar (n / 16), hexDigitChar (n % 16)])

private def oldPosnString : Flapjack.Parser.Posn → String
  | .posn row col => s!"{row}:{col}"
  | .eofPt => "EOF"
  | .unknownPt => "UNKNOWN"

private def oldErrorString (errors : List Flapjack.Parser.ParseError) : String :=
  String.intercalate "\n" (errors.map fun error =>
    s!"{error.message} @ {oldPosnString error.locs.start}..{oldPosnString error.locs.stop}")

private def newLocnString : Flapjack.Misc.Location.Locn → String
  | .unknownPt => "UNKNOWN"
  | .eofPt => "EOF"
  | .posn row col => s!"{row}:{col}"

private def newLocsString (locs : Flapjack.Misc.Location.Locs) : String :=
  match locs with
  | .locs start stop => s!"{newLocnString start}..{newLocnString stop}"

private def newErrorString
    (errors : List (Flapjack.Basis.Pure.MlString.MlString × Flapjack.Misc.Location.Locs)) :
    String :=
  String.intercalate "\n" (errors.map fun pair =>
    s!"{Flapjack.Basis.Pure.MlString.toStringOfBytes pair.1} @ {newLocsString pair.2}")

private def oldParse (source : String) :
    Except (List Flapjack.Parser.ParseError) (List (Flapjack.Decl (BitVec 64))) :=
  Flapjack.Parser.parseTopDecs (fun value => BitVec.ofInt 64 value) source true

private def newParse (input : ByteArray) :
    Sum (List (DeclHOL 64))
      (List (Flapjack.Basis.Pure.MlString.MlString × Flapjack.Misc.Location.Locs)) :=
  Flapjack.Pancake.Parser.parseTopDecs (width := 64) (byteArrayHolChars input)

private def parseOne (input : ByteArray) : String × String × String × String × String :=
  let newResult := newParse input
  let newStatus := match newResult with | .inl _ => "ok" | .inr _ => "err"
  let newErrors := match newResult with
    | .inl _ => ""
    | .inr errors => newErrorString errors
  match String.fromUTF8? input with
  | none => ("old-invalid-utf8", newStatus, "na", "", newErrors)
  | some source =>
      match oldParse source with
      | .error errors => ("err", newStatus, "na", oldErrorString errors, newErrors)
      | .ok oldDecls =>
          match newResult with
          | .inr errors => ("ok", newStatus, "false", "", newErrorString errors)
          | .inl newDecls =>
              let converted := newDecls.map (declOfHOL (width := 64))
              let equal := reprStr converted == reprStr oldDecls
              ("ok", newStatus, if equal then "true" else "false", "", "")

private def newErrorsText
    (errors : List (Flapjack.Basis.Pure.MlString.MlString × Flapjack.Misc.Location.Locs)) :
    String :=
  newErrorString errors

private def parseRiscVFormat : String → Option Flapjack.RiscV.NativeCLI.Format
  | "assembly" => some .assembly
  | "hex" => some .hex
  | "sections" => some .sections
  | _ => none

private def compileNewRiscV (input : ByteArray) (format : Flapjack.RiscV.NativeCLI.Format) :
    Except String (List String × String) :=
  match newParse input with
  | .inr errors => .error s!"parse error: {newErrorsText errors}"
  | .inl decls =>
      let oldDecls := decls.map (declOfHOL (width := 64))
      let checked := Flapjack.staticCheck oldDecls
      match checked.1 with
      | .error error =>
          .error (Flapjack.sourceRiscVImageErrorDescription (.static error))
      | .ok _ =>
          let declarations := Flapjack.Pancake.PanToTarget.mainFirstHOL decls
          match Flapjack.Pancake.Proofs.PanToTarget.compileProgAsmFastChecked
              Flapjack.Compiler.Encoders.RiscV.riscvUnsupported
              Flapjack.Compiler.Backend.RiscVConfig.pancakeRiscVBackendConfig
              Flapjack.Compiler.Encoders.RiscV.Target.riscvConfig declarations with
          | .error (.wordToStack failure) =>
              .error (Flapjack.sourceRiscVImageErrorDescription (.wordStackGuard failure))
          | .error (.labEncoding failure) =>
              .error (Flapjack.sourceRiscVImageErrorDescription (.labEncodingGuard failure))
          | .error (.labToTarget failure) =>
              .error (Flapjack.sourceRiscVImageErrorDescription (.artifactFailure failure))
          | .ok (bytes, bitmaps, config) =>
              .ok (checked.2.map (fun warning => s!"{repr warning}"),
                Flapjack.RiscV.NativeCLI.render format bytes bitmaps config)

private def compileNewArm8 (input : ByteArray) (format : Flapjack.RiscV.NativeCLI.Format) :
    Except String (List String × String) :=
  match newParse input with
  | .inr errors => .error s!"parse error: {newErrorsText errors}"
  | .inl decls =>
      let oldDecls := decls.map (declOfHOL (width := 64))
      let checked := Flapjack.staticCheck oldDecls
      match checked.1 with
      | .error error => .error s!"static check failed: {repr error}"
      | .ok _ =>
          let declarations := Flapjack.Pancake.PanToTarget.mainFirstHOL decls
          match Flapjack.Pancake.Proofs.PanToTarget.compileProgAsmFast
              Flapjack.Compiler.Backend.Arm8Config.pancakeArm8BackendConfig
              Flapjack.Compiler.Encoders.Arm8.arm8Config declarations with
          | none => .error "ARMv8 backend compilation failed"
          | some (bytes, bitmaps, config) =>
              .ok (checked.2.map (fun warning => s!"{repr warning}"),
                Flapjack.Arm8.NativeCLI.render format declarations bytes bitmaps config)

private def compileNewX64 (input : ByteArray) (format : Flapjack.RiscV.NativeCLI.Format) :
    Except String (List String × String) :=
  match newParse input with
  | .inr errors => .error s!"parse error: {newErrorsText errors}"
  | .inl decls =>
      let oldDecls := decls.map (declOfHOL (width := 64))
      let checked := Flapjack.staticCheck oldDecls
      match checked.1 with
      | .error error => .error s!"static check failed: {repr error}"
      | .ok _ =>
          let declarations := Flapjack.Pancake.PanToTarget.mainFirstHOL decls
          match Flapjack.Pancake.Proofs.PanToTarget.compileProgAsmFast
              Flapjack.Compiler.Backend.X64Config.pancakeX64BackendConfig
              Flapjack.Compiler.Encoders.X64.x64Config declarations with
          | none => .error "x86-64 backend compilation failed"
          | some (bytes, bitmaps, config) =>
              .ok (checked.2.map (fun warning => s!"{repr warning}"),
                Flapjack.X64.NativeCLI.render format declarations bytes bitmaps config)

private def emitResult : Except String (List String × String) → IO UInt32
  | .error message => do
      IO.eprintln s!"flapjack-compile: {message}"
      pure 1
  | .ok (warnings, text) => do
      for warning in warnings do
        IO.eprintln s!"warning: {warning}"
      IO.print text
      pure 0

private def readInput (path? : Option String) : IO ByteArray := do
  match path? with
  | some path => IO.FS.readBinFile path
  | none => (← IO.getStdin).readBinToEnd

private def parseBatch (listPath : String) : IO UInt32 := do
  let manifest ← IO.FS.readFile listPath
  let lines := (String.splitOn manifest "\n").filter (fun line => !line.isEmpty)
  for line in lines do
    let fields := String.splitOn line "\t"
    match fields with
    | [id, path] =>
        let input ← IO.FS.readBinFile path
        let (oldStatus, newStatus, treesEqual, oldErr, newErr) := parseOne input
        IO.println s!"{id}\t{oldStatus}\t{newStatus}\t{treesEqual}\t{hexOfString oldErr}\t{hexOfString newErr}"
    | _ => IO.eprintln s!"bad manifest line: {line}"
  pure 0

private def compileNew (target : String) (formatName : String) (path? : Option String) :
    IO UInt32 := do
  let some format := parseRiscVFormat formatName
    | IO.eprintln s!"unknown format: {formatName}"; pure 2
  let input ← readInput path?
  let result :=
    match target with
    | "riscv64" => compileNewRiscV input format
    | "arm8" => compileNewArm8 input format
    | "x64" => compileNewX64 input format
    | _ => .error s!"unknown target: {target}"
  emitResult result

end ParserCompareMain

def main (args : List String) : IO UInt32 := do
  match args with
  | ["parse-batch", listPath] => ParserCompareMain.parseBatch listPath
  | ["compile-new", target, format, path] =>
      ParserCompareMain.compileNew target format (some path)
  | ["compile-new", target, format] =>
      ParserCompareMain.compileNew target format none
  | _ =>
      IO.eprintln "usage: parser-compare parse-batch LIST | compile-new TARGET FORMAT [PATH]"
      pure 2
