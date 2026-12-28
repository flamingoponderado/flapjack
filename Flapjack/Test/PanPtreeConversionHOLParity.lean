module

public import Flapjack.Parser
public import Flapjack.Pancake.Parser.PanPtreeConversion

-- Checks below run compiled code from these modules.
public meta import Flapjack.Parser
public meta import Flapjack.Parser.Grammar
public meta import Flapjack.Pancake.Parser.PanPtreeConversion
public meta import Flapjack.Basis.Pure.MlString
public meta import Flapjack.Misc.Location
@[expose] public section

/-! Source-to-declaration parity for the exact PanPtreeConversion port against
the original HOL `parse_topdecs_to_ast` rows in
`scripts/hol-probes/pan_ptree_conversion_parity_probe.out`.

The executable production lexer/grammar supplies the concrete source parse
tree; this test converts that tree to the exact reviewed grammar carrier and
runs the ported `convTopDecList`. The resulting exact declarations are then
decoded to the production carrier and passed through the executable production
localisation (which reproduces HOL's localise_topdecs, including the same
Load32/Store32 catch-all gaps; the exact `localiseTopDecs` is noncomputable
solely because HOL's `mlstring$compare` is noncomputable in Lean). The expected
HOL rows cover simple declarations, struct/exception declarations, localisation
of parameters, and the Load32/Store32 catch-all gaps. -/

namespace Flapjack.Test.PanPtreeConversionHOLParity

open Flapjack.Basis.Pure.MlString

private abbrev ExactTree :=
  Flapjack.Misc.Grammar.ParseTree Flapjack.Pancake.Parser.Token
    Flapjack.Pancake.Parser.PancakeNT Flapjack.Misc.Location.Locs

private def keywordToExact :
    Flapjack.Parser.Keyword → Flapjack.Pancake.Parser.Keyword
  | .skipK => .skipK
  | .stK => .stK
  | .stwK => .stwK
  | .st8K => .st8K
  | .st16K => .st16K
  | .st32K => .st32K
  | .ifK => .ifK
  | .elseK => .elseK
  | .whileK => .whileK
  | .brK => .brK
  | .contK => .contK
  | .throwK => .throwK
  | .retK => .retK
  | .ticK => .ticK
  | .varK => .varK
  | .tryK => .tryK
  | .catchK => .catchK
  | .biwK => .biwK
  | .namedK => .namedK
  | .ldsK => .ldsK
  | .ld8K => .ld8K
  | .ldwK => .ldwK
  | .ld16K => .ld16K
  | .ld32K => .ld32K
  | .baseK => .baseK
  | .topK => .topK
  | .inK => .inK
  | .funK => .funK
  | .exportK => .exportK
  | .trueK => .trueK
  | .falseK => .falseK
  | .inlineK => .inlineK
  | .exceptionK => .exceptionK

private def tokenToExact :
    Flapjack.Parser.Token → Flapjack.Pancake.Parser.Token
  | .andT => .andT
  | .orT => .orT
  | .boolAndT => .boolAndT
  | .boolOrT => .boolOrT
  | .xorT => .xorT
  | .notT => .notT
  | .arrowT => .arrowT
  | .eqT => .eqT
  | .neqT => .neqT
  | .lessT => .lessT
  | .greaterT => .greaterT
  | .geqT => .geqT
  | .leqT => .leqT
  | .lowerT => .lowerT
  | .higherT => .higherT
  | .higheqT => .higheqT
  | .loweqT => .loweqT
  | .plusT => .plusT
  | .minusT => .minusT
  | .dotT => .dotT
  | .starT => .starT
  | .lslT => .lslT
  | .lsrT => .lsrT
  | .asrT => .asrT
  | .rorT => .rorT
  | .intT n => .intT n
  | .identT name => .identT (ofString name).explode
  | .foreignIdent name => .foreignIdent (ofString name).explode
  | .lParT => .lParT
  | .rParT => .rParT
  | .commaT => .commaT
  | .semiT => .semiT
  | .colonT => .colonT
  | .addrT => .addrT
  | .lBrakT => .lBrakT
  | .rBrakT => .rBrakT
  | .lCurT => .lCurT
  | .rCurT => .rCurT
  | .assignT => .assignT
  | .staticT => .staticT
  | .noinlineT => .noinlineT
  | .defaultShT => .defaultShT
  | .keywordT keyword => .keywordT (keywordToExact keyword)
  | .annotCommentT text => .annotCommentT (ofString text).explode
  | .lexErrorT message => .lexErrorT (ofString message)

private def posnToExact : Flapjack.Parser.Posn → Flapjack.Misc.Location.Locn
  | .posn row col => .posn row col
  | .eofPt => .eofPt
  | .unknownPt => .unknownPt

private def locsToExact (locs : Flapjack.Parser.Locs) :
    Flapjack.Misc.Location.Locs :=
  .locs (posnToExact locs.start) (posnToExact locs.stop)

private def ntToExact :
    Flapjack.Parser.Nonterminal → Flapjack.Pancake.Parser.PancakeNT
  | .topDecList => .TopDecListNT
  | .structName => .StructNameNT
  | .fieldNameList => .FieldNameListNT
  | .funNT => .FunNT
  | .prog => .ProgNT
  | .block => .BlockNT
  | .stmt => .StmtNT
  | .exp => .ExpNT
  | .dec => .DecNT
  | .globalDec => .GlobalDecNT
  | .assign => .AssignNT
  | .store => .StoreNT
  | .storeByte => .StoreByteNT
  | .store32 => .Store32NT
  | .ifNT => .IfNT
  | .whileNT => .WhileNT
  | .call => .CallNT
  | .ret => .RetNT
  | .handle => .HandleNT
  | .extCall => .ExtCallNT
  | .throwNT => .ThrowNT
  | .returnNT => .ReturnNT
  | .decCall => .DecCallNT
  | .retCall => .RetCallNT
  | .argList => .ArgListNT
  | .paramList => .ParamListNT
  | .eBoolAnd => .EBoolAndNT
  | .eEq => .EEqNT
  | .eCmp => .ECmpNT
  | .eLoad => .ELoadNT
  | .eLoadByte => .ELoadByteNT
  | .eLoad32 => .ELoad32NT
  | .eXor => .EXorNT
  | .eOr => .EOrNT
  | .eAnd => .EAndNT
  | .eShift => .EShiftNT
  | .eAdd => .EAddNT
  | .eMul => .EMulNT
  | .eNot => .ENotNT
  | .eField => .EFieldNT
  | .eBase => .EBaseNT
  | .rawStruct => .RawStructNT
  | .nmdStruct => .NmdStructNT
  | .nmdFieldList => .NmdFieldListNT
  | .nmdField => .NmdFieldNT
  | .shapedIdent => .ShapedIdentNT
  | .shape => .ShapeNT
  | .shapeComb => .ShapeCombNT
  | .eqOps => .EqOpsNT
  | .cmpOps => .CmpOpsNT
  | .shiftOps => .ShiftOpsNT
  | .addOps => .AddOpsNT
  | .mulOps => .MulOpsNT
  | .sharedLoad => .SharedLoadNT
  | .sharedLoadByte => .SharedLoadByteNT
  | .sharedLoad16 => .SharedLoad16NT
  | .sharedLoad32 => .SharedLoad32NT
  | .sharedStore => .SharedStoreNT
  | .sharedStoreByte => .SharedStoreByteNT
  | .sharedStore16 => .SharedStore16NT
  | .sharedStore32 => .SharedStore32NT
  | .exnDec => .ExnDecNT

mutual
  private def treeToExact : Flapjack.Parser.ParseTree → ExactTree
    | .lf token loc =>
        .leaf (.tok (tokenToExact token), locsToExact loc)
    | .nd nonterminal children loc =>
        .node (.inl (ntToExact nonterminal), locsToExact loc)
          (treesToExact children)
  termination_by tree => sizeOf tree

  private def treesToExact :
      List Flapjack.Parser.ParseTree → List ExactTree
    | [] => []
    | tree :: rest => treeToExact tree :: treesToExact rest
  termination_by trees => sizeOf trees
end

private def exactConvert (source : String) :
    Option (List (Flapjack.Pancake.PanLang.DeclHOL 64)) :=
  match Flapjack.Parser.safePancakeLex source with
  | .error _ => none
  | .ok tokens =>
      match Flapjack.Parser.runGrammar Flapjack.Parser.gTopDecList tokens with
      | .error _ => none
      | .ok tree =>
          Flapjack.Pancake.Parser.convTopDecList (width := 64)
            (treeToExact tree)

private def sourceDeclarations (source : String) :
    Option (List (Flapjack.Decl (BitVec 64))) :=
  match exactConvert source with
  | none => none
  | some declarations =>
      some (Flapjack.Parser.localiseDecls
        (declarations.map Flapjack.Pancake.PanLang.declOfHOL))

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

private def expectedProd (declarations :
    List (Flapjack.Pancake.PanLang.DeclHOL 64)) :
    List (Flapjack.Decl (BitVec 64)) :=
  declarations.map Flapjack.Pancake.PanLang.declOfHOL

private def parityCheck : Bool :=
  sameAst (sourceDeclarations "var 1 x = 1;")
    (some (expectedProd varExpected)) &&
  sameAst (sourceDeclarations "struct Pair { 1 left, 1 right } exception E : 1;")
    (some (expectedProd structExnExpected)) &&
  sameAst (sourceDeclarations "fun f(1 a) { return a + b; }")
    (some (expectedProd funExpected)) &&
  sameAst (sourceDeclarations "fun f() { var 1 z = 7; return ld32 z; }")
    (some (expectedProd load32Expected)) &&
  sameAst (sourceDeclarations "fun f() { var 1 z = 7; st32 z, z; }")
    (some (expectedProd store32Expected))

#guard parityCheck

end Flapjack.Test.PanPtreeConversionHOLParity
