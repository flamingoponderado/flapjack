module

public import Flapjack.X64.NativeCLIAdapter

import all Flapjack.X64.NativeCLIAdapter

@[expose] public section

/-! The two-word form of an unaligned load compiles to the machine code of one load
(`unalignedLoad?`, `docs/TURBO-OPTIMIZATIONS.md` item 16).

`twoWords` is the text that con-panqueque's macro `LDU(q)` expands to. The passes in front of
instruction selection rearrange it, so a change in any of them could keep `unalignedLoad?` from
recognising it. That would cost speed only and no proof would notice; these checks do: a program
with `twoWords q` must give the same bytes as the program with the load `lds 1 q`. -/
namespace Flapjack.Test.UnalignedLoad
open Flapjack

def twoWords (q : String) : String :=
  s!"(((lds 1 ({q} & 18446744073709551608)) >>> (({q} & 7) << 3)) | " ++
  s!"(((lds 1 (({q} & 18446744073709551608) + 8)) << 1) << (63 ^ (({q} & 7) << 3))))"

def oneLoad (q : String) : String := s!"(lds 1 ({q}))"

/-- Loads at a variable, at a variable plus an offset, at a sum, at an address that is itself
loaded, and as operands of a comparison, a sum and a call. -/
def program (load : String → String) : String :=
  "fun 1 f(1 p, 1 i) {\n" ++
  s!"  var 1 a = {load "p"};\n" ++
  s!"  var 1 b = {load "(p + 24)"};\n" ++
  s!"  var 1 c = {load "(p + i)"};\n" ++
  s!"  if {load "(p + i + 8)"} == a \{ return b; }\n" ++
  s!"  var 1 d = {load "(lds 1 (p + 40))"};\n" ++
  s!"  st p + 64, {load "(p + 1)"} + i;\n" ++
  s!"  var 1 e = f({load "(i + 3)"}, d);\n" ++
  "  return a + b + c + d + e;\n" ++
  "}\n" ++
  "fun 1 main() {\n  var 1 r = f(@base, 3);\n  return r;\n}\n"

def hex (source : String) : Except String String :=
  match X64.NativeCLI.output .hex [] .ln source with
  | .error message => .error message
  | .ok (_, text) => .ok text

def check (name one two : String) : IO Bool := do
  match hex one, hex two with
  | .ok a, .ok b =>
      if a == b then
        IO.println s!"PASS unaligned load is one load: {name}"
        return true
      IO.eprintln s!"FAIL unaligned load is one load: {name}: {a.length} and {b.length} characters"
      return false
  | .error e, _ | _, .error e =>
      IO.eprintln s!"FAIL unaligned load is one load: {name}: {e}"
      return false

def runChecks : IO Bool := do
  check "program" (program oneLoad) (program twoWords)

end Flapjack.Test.UnalignedLoad
