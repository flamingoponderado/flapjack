import Flapjack.X64.LayoutHint

/-! `x64main`: Pancake on stdin, x86-64 assembly on stdout.

* `x64main`: every function gets a colouring from the built-in untrusted allocator
  (`Flapjack/X64/ColourAlloc.lean`), checked like those of `--colours`.
* `x64main --irc`: every function is coloured by the verified allocator.
* `x64main --emit-colours OUT`: write the built-in allocator's table to `OUT`.
* `x64main --dump OUT`: write the allocator inputs of every function to `OUT`.
* `x64main --colours FILE`: compile with the colouring table in `FILE` (one line per
  function: its index, then `name colour` pairs). Each colouring is checked by the
  verified `oracleColourOk`; a rejected or missing one falls back to the verified
  allocator. `x64CLIOutput_correct` covers every table.
* `x64main --layout FILE`: as `x64main`, with the layout hints in `FILE` (lines `section label
  hint`, `Flapjack/X64/LayoutHint.lean`). `x64CLIOutput_correct` covers every hint.
* `x64main --labels OUT`: write the conditionals that take a hint to `OUT`.
* `x64main --check-colours FILE`: report how many colourings of `FILE` are accepted.
-/

open Flapjack

def compileWith (col : List (Option (Spt Nat))) (source : String)
    (lay : Flapjack.Spt (Flapjack.Spt Nat) := .ln) : IO UInt32 := do
  match Flapjack.X64.NativeCLI.output .assembly col lay source with
  | .error message =>
      IO.eprintln s!"x64main: {message}"
      return 1
  | .ok (warnings, text) =>
      for warning in warnings do
        IO.eprintln s!"warning: {warning}"
      IO.print text
      return 0

def main (args : List String) : IO UInt32 := do
  let source ← (← IO.getStdin).readToEnd
  match args with
  | [] =>
      match X64.ColourAlloc.tableFor source with
      | none => compileWith [] source
      | some col => compileWith col source
  | ["--irc"] => compileWith [] source
  | ["--emit-colours", out] =>
      match X64.ColourAlloc.tableFor source with
      | none => IO.eprintln "x64main: parse error"; return 1
      | some col => IO.FS.writeFile out (X64.ColourAlloc.showTable col); return 0
  | ["--colours", file] =>
      compileWith (X64.ColourOracle.table (← IO.FS.readFile file)) source
  | ["--layout", file] =>
      let lay := X64.LayoutHint.read (← IO.FS.readFile file)
      match X64.ColourAlloc.tableFor source with
      | none => compileWith [] source lay
      | some col => compileWith col source lay
  | ["--labels", out] =>
      match X64.LayoutHint.dump ((X64.ColourAlloc.tableFor source).getD []) source with
      | none => IO.eprintln "x64main: parse error"; return 1
      | some lines =>
          let h ← IO.FS.Handle.mk out .write
          for line in lines do
            h.putStr line
          return 0
  | ["--dump", out] =>
      match X64.ColourOracle.dump source with
      | none => IO.eprintln "x64main: parse error"; return 1
      | some parts =>
          let h ← IO.FS.Handle.mk out .write
          for part in parts do
            h.putStr part
          return 0
  | ["--check-colours", file] =>
      match X64.ColourOracle.checkTable source
          (X64.ColourOracle.table (← IO.FS.readFile file)) with
      | none => IO.eprintln "x64main: parse error"; return 1
      | some (n, given, rejected) =>
          IO.eprintln s!"{n} functions, {given} colourings, {rejected.length} rejected {rejected}"
          return (if rejected.isEmpty then 0 else 1)
  | _ =>
      IO.eprintln "usage: x64main [--irc | --emit-colours OUT | --colours FILE | --layout FILE | --labels OUT | --dump OUT | --check-colours FILE] < prog.pnk"
      return 2
