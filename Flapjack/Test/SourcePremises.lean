module

public import Flapjack.X64.NativeCLIAdapter
public import Flapjack.Arm8.NativeCLIAdapter

-- Checks below run compiled code from these modules.
public meta import Flapjack.X64.NativeCLIAdapter
public meta import Flapjack.Arm8.NativeCLIAdapter
@[expose] public section

/-!
Tests of `failedSourcePremises`, the driver's check of what the correctness theorem assumes of
the source program. Flapjack-only behaviour; HOL has no such check, so there is no probe.
-/

namespace Flapjack.Test.SourcePremises

open Flapjack Flapjack.Pancake.PanLang Flapjack.Pancake.PanToTarget
open Flapjack.Basis.Pure.MlString

def failedOfSource (source : String) : Option (List SourcePremise) :=
  match Parser.parseTopDecs (fun value => BitVec.ofInt 64 value) source with
  | .ok declarations => some (failedSourcePremises (declarations.map declToHOL))
  | .error _ => none

def goodSource : String :=
  "fun 1 double(1 x) { return x * 2; } fun 1 main() { var 1 r = double(3); return r; }"

def noMainSource : String := "fun 1 f(1 x) { return x; }"

#guard failedOfSource goodSource == some []
#guard failedOfSource noMainSource == some [.hasMain]
#guard failedOfSource "fun 1 main() { return 0; } fun 1 f(1 x, 1 x) { return x; }" ==
  some [.distinctParams]
#guard failedOfSource
    "fun 1 f() { return 0; } fun 1 main() { return 0; } fun 1 f() { return 1; }" ==
  some [.distinctFunctions]

/-- `main` returning a multiplication of `arguments`. -/
def multiplication (arguments : List (ExpHOL 64)) : List (DeclHOL 64) :=
  [.function { name := ofString "main", inline := false, exported := false, params := [],
               body := .return (.op .add [.panop .mul arguments, .const 1]), returnShape := .one }]

#guard failedSourcePremises (multiplication [.const 2, .const 3]) == []
#guard failedSourcePremises (multiplication [.const 2]) == [.binaryPanops]
#guard failedSourcePremises (multiplication [.const 2, .const 3, .const 4]) == [.binaryPanops]
#guard failedSourcePremises (multiplication [.const 2] ++ multiplication [.const 2]) ==
  [.distinctFunctions, .binaryPanops]

/-- The warnings of a successful run. -/
def warningsOf (run : Except String (List String × String)) : Option (List String) :=
  run.toOption.map Prod.fst

-- Every driver compiles a program without `main` and warns; a covered program gives no warning.
#guard [RiscV.NativeCLI.output .hex, X64.NativeCLI.output .hex, Arm8.NativeCLI.output .hex].all
  fun output =>
    warningsOf (output noMainSource) == some [SourcePremise.hasMain.warning] &&
      warningsOf (output goodSource) == some []

end Flapjack.Test.SourcePremises
