module

public import Flapjack.Pancake.Parser.PanPtreeConversion.Executable
public import Flapjack.Parser
public import Flapjack.Pancake.PanLang

@[expose] public section

/-! Executable PanPtreeConversion parity over the 159 checked-in Pancake
programs: the exact executable parser agrees with production
`Flapjack.Parser.parseTopDecs` at `locations := true`. -/
namespace Flapjack.Test.PanPtreeConversionExecutableParity

open Flapjack.Basis.Pure.MlString

def sameAst {α : Type} [Repr α] (actual expected : α) : Bool :=
  reprStr actual == reprStr expected

def checkFiles : IO (Nat × Nat) := do
  let dir : System.FilePath := System.FilePath.mk "Flapjack/Test/OriginalPancake"
  let entries ← dir.readDir
  let files := (entries.filter (fun e => e.fileName.endsWith ".pnk")).map
    (fun e => e.path)
  let files := files.qsort (fun a b => a.toString < b.toString)
  let mut ok := 0
  let mut bad := 0
  for f in files do
    let source ← IO.FS.readFile f
    match Flapjack.Parser.parseTopDecs
        (fun value => BitVec.ofInt 64 value) source true with
    | .error _ => bad := bad + 1
    | .ok prod =>
        match Flapjack.Pancake.Parser.parseTopDecs (width := 64)
            (ofString source).explode with
        | .inl decs =>
            let converted := decs.map Flapjack.Pancake.PanLang.declOfHOL
            if sameAst converted prod then
              ok := ok + 1
            else
              bad := bad + 1
        | .inr _ => bad := bad + 1
  pure (ok, bad)

def runChecks : IO Bool := do
  let (ok, bad) ← checkFiles
  if ok == 159 && bad == 0 then
    IO.println s!"PASS executable PanPtreeConversion parity: {ok} programs"
    pure true
  else
    IO.eprintln s!"FAIL executable PanPtreeConversion parity: ok={ok} bad={bad}"
    pure false

end Flapjack.Test.PanPtreeConversionExecutableParity
