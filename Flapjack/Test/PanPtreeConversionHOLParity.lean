module

public import Flapjack.Pancake.Parser.PanPtreeConversion.Executable

-- Checks below run compiled code from this module.
public meta import Flapjack.Pancake.Parser.PanPtreeConversion.Executable
public meta import Flapjack.Basis.Pure.MlString
@[expose] public section

/-! Source-to-declaration parity for the exact PanPtreeConversion port against
the original HOL `parse_topdecs_to_ast` rows in
`scripts/hol-probes/pan_ptree_conversion_parity_probe.out`.

The executable exact parser now runs directly on the source text through the
reviewed lexer, PEG grammar, tree conversion and localisation. The expected HOL
rows cover simple declarations, struct/exception declarations, localisation of
parameters, and the Load32/Store32 catch-all gaps. -/

namespace Flapjack.Test.PanPtreeConversionHOLParity

open Flapjack.Basis.Pure.MlString

private def parseSource (source : String) :
    Option (List (Flapjack.Pancake.PanLang.DeclHOL 64)) :=
  match Flapjack.Pancake.Parser.parseTopDecs (width := 64)
      (ofString source).explode with
  | .inl declarations => some declarations
  | .inr _ => none

private def sameAst {α : Type} [Repr α] (actual expected : α) : Bool :=
  reprStr actual == reprStr expected

private def varExpected : List (Flapjack.Pancake.PanLang.DeclHOL 64) :=
  [.decl .one (ofString "x") (.const (BitVec.ofInt 64 1))]

private def structExnExpected : List (Flapjack.Pancake.PanLang.DeclHOL 64) :=
  [.name (ofString "Pair") [(ofString "left", .one), (ofString "right", .one)],
   .exnDecl (ofString "E") .one]

private def funExpected : List (Flapjack.Pancake.PanLang.DeclHOL 64) :=
  [.function
    { name := ofString "f", inline := false, exported := false,
      params := [(ofString "a", .one)],
      body := .seq
        (.annot (ofString "location") (ofString "(1:18 1:22)"))
        (.return (.op .add
          [.var .local (ofString "a"), .var .global (ofString "b")])),
      returnShape := .one }]

private def load32Expected : List (Flapjack.Pancake.PanLang.DeclHOL 64) :=
  [.function
    { name := ofString "f", inline := false, exported := false,
      params := [],
      body := .seq
        (.annot (ofString "location") (ofString "(1:12 1:32)"))
        (.dec (ofString "z") .one (.const (BitVec.ofInt 64 7))
          (.seq
            (.annot (ofString "location") (ofString "(1:31 1:32)"))
            (.return (.load32 (.var .global (ofString "z")))))),
      returnShape := .one }]

private def store32Expected : List (Flapjack.Pancake.PanLang.DeclHOL 64) :=
  [.function
    { name := ofString "f", inline := false, exported := false,
      params := [],
      body := .seq
        (.annot (ofString "location") (ofString "(1:12 1:27)"))
        (.dec (ofString "z") .one (.const (BitVec.ofInt 64 7))
          (.seq
            (.annot (ofString "location") (ofString "(1:24 1:27)"))
            (.store32 (.var .global (ofString "z"))
              (.var .global (ofString "z"))))),
      returnShape := .one }]

private def parityCheck : Bool :=
  sameAst (parseSource "var 1 x = 1;") (some varExpected) &&
  sameAst (parseSource "struct Pair { 1 left, 1 right } exception E : 1;")
    (some structExnExpected) &&
  sameAst (parseSource "fun f(1 a) { return a + b; }")
    (some funExpected) &&
  sameAst (parseSource "fun f() { var 1 z = 7; return ld32 z; }")
    (some load32Expected) &&
  sameAst (parseSource "fun f() { var 1 z = 7; st32 z, z; }")
    (some store32Expected)

#guard parityCheck

end Flapjack.Test.PanPtreeConversionHOLParity
