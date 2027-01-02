module

public import Flapjack.Pancake.PanToTarget
public import Flapjack.Pancake.Semantics.PanProps

@[expose] public section

/-!
# Checking what the correctness theorem assumes of the source program

`panToTargetCompileSemantics` and the theorems built on it assume five simple facts about the
program: it has a `main` function, the parameters of each function are distinct, the function
names are distinct, every `Panop` has two arguments (`pancake_good_code`), and it declares fewer
than 2^64 exceptions. Compilation succeeds without some of them. In particular, `compile_prog`
adds a `main` that returns 0 to a program without one.

`failedSourcePremises` checks these facts, and the drivers report the ones that fail as warnings.
`Flapjack/Pancake/Proofs/PanToTarget/SourcePremises.lean` proves that the facts hold when the
list is empty. Flapjack driver infrastructure; HOL has no such check.
-/

namespace Flapjack.Pancake.PanToTarget

open Flapjack Flapjack.Pancake.PanLang Flapjack.Basis.Pure.MlString

/-- The facts that the correctness theorem assumes of the source program. -/
inductive SourcePremise where
  | hasMain
  | distinctParams
  | distinctFunctions
  | binaryPanops
  | exceptionCount
  deriving DecidableEq, Repr

/-- The warning that the drivers print when the fact does not hold. -/
def SourcePremise.warning (premise : SourcePremise) : String :=
  "the compiler correctness theorem does not cover this program: " ++
    match premise with
    | .hasMain => "it has no main function (the compiler adds one that returns 0)"
    | .distinctParams => "a function has two parameters with the same name"
    | .distinctFunctions => "two functions have the same name"
    | .binaryPanops => "a multiplication does not have exactly two operands"
    | .exceptionCount => "it declares 2^64 or more exceptions"

/-- Every `Panop` in the declaration has two arguments; the same check as `goodPanopsHOL`, which
the executables do not import. -/
def binaryPanopsDecl {width : Nat} [NeZero width] : DeclHOL width → Bool
  | .function fi => everyExpListHOL binary (expsOfHOL fi.body)
  | .decl _ _ exp => everyExpHOL binary exp
  | _ => true
where
  /-- The expression is not a `Panop`, or has two arguments. -/
  binary : ExpHOL width → Bool
    | .panop _ es => decide (es.length = 2)
    | _ => true

/-- Whether `premise` holds of the program, as it is before `mainFirstHOL`. Parameter names are
compared without their shapes, which is stricter than the theorem needs. -/
def SourcePremise.holds {width : Nat} [NeZero width] (program : List (DeclHOL width)) :
    SourcePremise → Bool
  | .hasMain => (functionsHOL program).any fun entry => entry.1 = ofString "main"
  | .distinctParams => (functionsHOL program).all fun entry =>
      decide (entry.2.1.map Prod.fst).Nodup
  | .distinctFunctions => decide ((functionsHOL program).map Prod.fst).Nodup
  | .binaryPanops => program.all binaryPanopsDecl
  | .exceptionCount => decide (sizeOfEidsHOL program < 2 ^ 64)

/-- The facts that do not hold of the program. -/
def failedSourcePremises {width : Nat} [NeZero width] (program : List (DeclHOL width)) :
    List SourcePremise :=
  [.hasMain, .distinctParams, .distinctFunctions, .binaryPanops, .exceptionCount].filter
    fun premise => !premise.holds program

end Flapjack.Pancake.PanToTarget
