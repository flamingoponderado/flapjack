module

public import Flapjack.Pancake.Parser.PanPEG

@[expose] public section

/-! `cakeml/pancake/parser/panPEGScript.sml`: the ML-generated lookup
equations `pancake_peg_applied` and `pancake_peg_applied'`. -/
namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.Misc.Grammar
open PancakeNT

/-- Original `pancake_peg_applied` (`panPEGScript.sml:440`): every rule
    key lookup of `pancake_peg` in datatype order. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "pancake_peg_applied"]
theorem pancake_peg_applied :
    holFapply pancakePeg.rules (Sum.inl TopDecListNT) =
      (
    choicel [
    .not (.any (fun _ : Token × Locs => mksubtree TopDecListNT []))
    (mksubtree TopDecListNT []),
    seql [mknt FunNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [mknt GlobalDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [mknt ExnDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [mknt StructNameNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [keepAnnot, mknt TopDecListNT] (mksubtree TopDecListNT)]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl StructNameNT) =
      (
    seql [consumeKw .namedK, keepIdent,
    consumeTok .lCurT, mknt FieldNameListNT, consumeTok .rCurT]
    (mksubtree StructNameNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl FieldNameListNT) =
      (
    seql [mknt ShapedIdentNT,
    .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
    (mksubtree FieldNameListNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl FunNT) =
      (
    seql [tryDefault (keepKw .inlineK) .noinlineT,
    tryDefault (keepKw .exportK) .staticT,
    consumeKw .funK,
    mknt ShapedIdentNT,
    consumeTok .lParT,
    choicel [mknt ParamListNT, .empty (mksubtree ParamListNT [])],
    consumeTok .rParT,
    consumeTok .lCurT,
    tryProgNT]
    (mksubtree FunNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ProgNT) =
      (
    choicel [
    seql [mknt BlockNT, mknt ProgNT] (mksubtree ProgNT),
    seql [mknt DecCallNT, tryProgNT] (mksubtree DecCallNT),
    seql [mknt DecNT, tryProgNT] (mksubtree DecNT),
    seql [keepAnnot, mknt ProgNT] (mksubtree ProgNT),
    seql [mknt StmtNT, consumeTok .semiT, mknt ProgNT] (mksubtree ProgNT),
    consumeTok .rCurT]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl BlockNT) =
      (choicel [mknt HandleNT, mknt IfNT, mknt WhileNT]) ∧
    holFapply pancakePeg.rules (Sum.inl StmtNT) =
      (
    choicel [keepKw .skipK,
    mknt CallNT,
    mknt AssignNT, mknt StoreNT,
    mknt StoreByteNT,
    mknt Store32NT,
    mknt SharedLoadByteNT,
    mknt SharedLoad16NT,
    mknt SharedLoad32NT,
    mknt SharedLoadNT,
    mknt SharedStoreByteNT,
    mknt SharedStore16NT,
    mknt SharedStore32NT,
    mknt SharedStoreNT,
    keepKw .brK, keepKw .contK,
    mknt ExtCallNT,
    mknt ThrowNT, mknt RetCallNT, mknt ReturnNT,
    keepKw .ticK,
    seql [consumeTok .lCurT, tryProgNT] id]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ExpNT) =
      (
    seql [mknt EBoolAndNT,
    .rpt (seql [consumeTok .boolOrT, mknt EBoolAndNT] id) List.flatten]
    (mksubtree ExpNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl DecNT) =
      (
    seql [consumeKw .varK, mknt ShapedIdentNT,
    consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
    (mksubtree DecNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl GlobalDecNT) =
      (
    seql [consumeKw .varK, mknt ShapedIdentNT,
    consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
    (mksubtree GlobalDecNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl AssignNT) =
      (
    seql [keepIdent, consumeTok .assignT, mknt ExpNT]
    (mksubtree AssignNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl StoreNT) =
      (
    seql [consumeKw .stK, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT] (mksubtree StoreNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl StoreByteNT) =
      (
    seql [consumeKw .st8K, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT] (mksubtree StoreByteNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl Store32NT) =
      (
    seql [consumeKw .st32K, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT] (mksubtree Store32NT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl IfNT) =
      (
    seql [consumeKw .ifK, mknt ExpNT, consumeTok .lCurT,
    tryProgNT,
    tryDefault (seql [consumeKw .elseK, consumeTok .lCurT, tryProgNT] id)
    (.keywordT .skipK)]
    (mksubtree IfNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl WhileNT) =
      (
    seql [consumeKw .whileK, mknt ExpNT,
    consumeTok .lCurT, tryProgNT] (mksubtree WhileNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl CallNT) =
      (
    seql [tryDefault (choicel [keepKw .retK, mknt RetNT])
    .notT,
    keepIdent,
    consumeTok .lParT, tryDefault (mknt ArgListNT) .notT,
    consumeTok .rParT]
    (mksubtree CallNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl RetNT) =
      (
    seql [keepIdent, consumeTok .assignT]
    (mksubtree RetNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl HandleNT) =
      (
    seql [consumeKw .tryK,
    tryDefault (mknt RetNT) .notT,
    keepIdent,
    consumeTok .lParT, tryDefault (mknt ArgListNT) .notT,
    consumeTok .rParT,
    consumeKw .catchK,
    keepIdent,
    consumeTok .arrowT,
    keepIdent,
    consumeTok .lCurT, tryProgNT]
    (mksubtree HandleNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ExtCallNT) =
      (
    seql [keepFfiIdent,
    consumeTok .lParT, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT,
    consumeTok .rParT]
    (mksubtree ExtCallNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ThrowNT) =
      (
    seql [consumeKw .throwK, keepIdent, mknt ExpNT]
    (mksubtree ThrowNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ReturnNT) =
      (
    seql [consumeKw .retK, mknt ExpNT]
    (mksubtree ReturnNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl DecCallNT) =
      (
    seql [consumeKw .varK, mknt ShapedIdentNT,
    consumeTok .assignT, keepIdent,
    consumeTok .lParT, tryPeg (mknt ArgListNT),
    consumeTok .rParT, consumeTok .semiT]
    (mksubtree DecCallNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl RetCallNT) =
      (
    seql [consumeKw .retK, keepIdent,
    consumeTok .lParT, tryPeg (mknt ArgListNT),
    consumeTok .rParT]
    (mksubtree RetCallNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ArgListNT) =
      (
    seql [mknt ExpNT,
    .rpt (seql [consumeTok .commaT, mknt ExpNT] id) List.flatten]
    (mksubtree ArgListNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ParamListNT) =
      (
    seql [mknt ShapedIdentNT,
    .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
    (mksubtree ParamListNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EBoolAndNT) =
      (
    seql [mknt EEqNT,
    .rpt (seql [consumeTok .boolAndT, mknt EEqNT] id) List.flatten]
    (mksubtree EBoolAndNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EEqNT) =
      (
    seql [mknt ECmpNT,
    tryPeg (seql [mknt EqOpsNT, mknt ECmpNT] id)]
    (mksubtree EEqNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ECmpNT) =
      (
    seql [mknt ELoadNT,
    tryPeg (seql [mknt CmpOpsNT, mknt ELoadNT] id)]
    (mksubtree ECmpNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ELoadNT) =
      (
    choicel [
    seql [consumeKw .ldsK, mknt ShapeNT, mknt ELoadByteNT]
    (mksubtree ELoadNT),
    mknt ELoadByteNT]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ELoadByteNT) =
      (
    choicel [
    seql [consumeKw .ld8K, mknt ELoad32NT] (mksubtree ELoadByteNT),
    mknt ELoad32NT]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ELoad32NT) =
      (
    choicel [
    seql [consumeKw .ld32K, mknt EOrNT] (mksubtree ELoad32NT),
    mknt EOrNT]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EXorNT) =
      (
    seql [mknt EAndNT,
    .rpt (seql [keepTok .xorT, mknt EAndNT] id) List.flatten]
    (mksubtree EXorNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EOrNT) =
      (
    seql [mknt EXorNT,
    .rpt (seql [keepTok .orT, mknt EXorNT] id) List.flatten]
    (mksubtree EOrNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EAndNT) =
      (
    seql [mknt EShiftNT,
    .rpt (seql [keepTok .andT, mknt EShiftNT] id) List.flatten]
    (mksubtree EAndNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EShiftNT) =
      (
    seql [mknt EAddNT,
    .rpt (seql [mknt ShiftOpsNT, mknt EAddNT] id) List.flatten]
    (mksubtree EShiftNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EAddNT) =
      (
    seql [mknt EMulNT,
    .rpt (seql [mknt AddOpsNT, mknt EMulNT] id) List.flatten]
    (mksubtree EAddNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EMulNT) =
      (
    seql [mknt ENotNT,
    .rpt (seql [mknt MulOpsNT, mknt ENotNT] id) List.flatten]
    (mksubtree EMulNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ENotNT) =
      (
    seql [tryPeg (keepTok .notT), mknt EFieldNT]
    (mksubtree ENotNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EFieldNT) =
      (
    seql [mknt EBaseNT,
    .rpt (seql [consumeTok .dotT,
    choicel [keepNat, keepIdent]] id) List.flatten]
    (mksubtree EFieldNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EBaseNT) =
      (
    choicel [
    seql [consumeTok .lParT, mknt ExpNT, consumeTok .rParT] id,
    keepKw .trueK, keepKw .falseK,
    mknt RawStructNT, mknt NmdStructNT,
    keepKw .baseK, keepKw .biwK, keepKw .topK,
    keepInt, keepIdent]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl RawStructNT) =
      (
    seql [consumeTok .lessT, mknt ArgListNT,
    consumeTok .greaterT] (mksubtree RawStructNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl NmdStructNT) =
      (
    seql [keepIdent, consumeTok .lessT,
    mknt NmdFieldListNT, consumeTok .greaterT]
    (mksubtree NmdStructNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl NmdFieldListNT) =
      (
    seql [mknt NmdFieldNT,
    .rpt (seql [consumeTok .commaT, mknt NmdFieldNT] id) List.flatten]
    (mksubtree NmdFieldListNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl NmdFieldNT) =
      (
    seql [keepIdent,
    consumeTok .assignT,
    mknt ExpNT]
    (mksubtree NmdFieldNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ShapedIdentNT) =
      (
    choicel [
    seql [mknt ShapeNT, keepIdent] id,
    seql [.empty (mkleaf (α := Token) (β := PancakeNT) (loc := Locs)
    (.defaultShT, unknownLoc)), keepIdent] id]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ShapeNT) =
      (
    choicel [keepInt,
    seql [consumeTok .lCurT, mknt ShapeCombNT, consumeTok .rCurT] id,
    keepIdent]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ShapeCombNT) =
      (
    seql [mknt ShapeNT,
    .rpt (.seq (consumeTok .commaT) (mknt ShapeNT) (fun _ b => b))
    List.flatten]
    (mksubtree ShapeCombNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl EqOpsNT) =
      (choicel [keepTok .eqT, keepTok .neqT]) ∧
    holFapply pancakePeg.rules (Sum.inl CmpOpsNT) =
      (
    choicel [keepTok .lessT, keepTok .geqT,
    keepTok .greaterT, keepTok .leqT, keepTok .lowerT, keepTok .higherT,
    keepTok .higheqT, keepTok .loweqT]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ShiftOpsNT) =
      (
    choicel [keepTok .lslT, keepTok .lsrT,
    keepTok .asrT, keepTok .rorT]
    ) ∧
    holFapply pancakePeg.rules (Sum.inl AddOpsNT) =
      (choicel [keepTok .plusT, keepTok .minusT]) ∧
    holFapply pancakePeg.rules (Sum.inl MulOpsNT) =
      (keepTok .starT) ∧
    holFapply pancakePeg.rules (Sum.inl SharedLoadNT) =
      (
    seql [consumeTok .notT, consumeKw .ldwK,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoadNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl SharedLoadByteNT) =
      (
    seql [consumeTok .notT, consumeKw .ld8K,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoadByteNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl SharedLoad16NT) =
      (
    seql [consumeTok .notT, consumeKw .ld16K,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoad16NT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl SharedLoad32NT) =
      (
    seql [consumeTok .notT, consumeKw .ld32K,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoad32NT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl SharedStoreNT) =
      (
    seql [consumeTok .notT, consumeKw .stwK,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStoreNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl SharedStoreByteNT) =
      (
    seql [consumeTok .notT, consumeKw .st8K,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStoreByteNT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl SharedStore16NT) =
      (
    seql [consumeTok .notT, consumeKw .st16K,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStore16NT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl SharedStore32NT) =
      (
    seql [consumeTok .notT, consumeKw .st32K,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStore32NT)
    ) ∧
    holFapply pancakePeg.rules (Sum.inl ExnDecNT) =
      (
    seql [consumeKw .exceptionK, keepIdent,
    consumeTok .colonT, mknt ShapeNT, consumeTok .semiT]
    (mksubtree ExnDecNT)
    )
 := by
  simp [holFapply, pancakePeg, HolFiniteMapExact.updateListEq,
    HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons,
    FUPDATE_LIST_HOL_nil, FUPDATE_HOL]

/-- Original `pancake_peg_applied'` (`panPEGScript.sml:447`): the
    same lookup equations for `pancake_peg with start := mknt FunNT`. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "pancake_peg_applied'"]
theorem pancake_peg_applied' :
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl TopDecListNT) =
      (
    choicel [
    .not (.any (fun _ : Token × Locs => mksubtree TopDecListNT []))
    (mksubtree TopDecListNT []),
    seql [mknt FunNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [mknt GlobalDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [mknt ExnDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [mknt StructNameNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [keepAnnot, mknt TopDecListNT] (mksubtree TopDecListNT)]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl StructNameNT) =
      (
    seql [consumeKw .namedK, keepIdent,
    consumeTok .lCurT, mknt FieldNameListNT, consumeTok .rCurT]
    (mksubtree StructNameNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl FieldNameListNT) =
      (
    seql [mknt ShapedIdentNT,
    .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
    (mksubtree FieldNameListNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl FunNT) =
      (
    seql [tryDefault (keepKw .inlineK) .noinlineT,
    tryDefault (keepKw .exportK) .staticT,
    consumeKw .funK,
    mknt ShapedIdentNT,
    consumeTok .lParT,
    choicel [mknt ParamListNT, .empty (mksubtree ParamListNT [])],
    consumeTok .rParT,
    consumeTok .lCurT,
    tryProgNT]
    (mksubtree FunNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ProgNT) =
      (
    choicel [
    seql [mknt BlockNT, mknt ProgNT] (mksubtree ProgNT),
    seql [mknt DecCallNT, tryProgNT] (mksubtree DecCallNT),
    seql [mknt DecNT, tryProgNT] (mksubtree DecNT),
    seql [keepAnnot, mknt ProgNT] (mksubtree ProgNT),
    seql [mknt StmtNT, consumeTok .semiT, mknt ProgNT] (mksubtree ProgNT),
    consumeTok .rCurT]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl BlockNT) =
      (choicel [mknt HandleNT, mknt IfNT, mknt WhileNT]) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl StmtNT) =
      (
    choicel [keepKw .skipK,
    mknt CallNT,
    mknt AssignNT, mknt StoreNT,
    mknt StoreByteNT,
    mknt Store32NT,
    mknt SharedLoadByteNT,
    mknt SharedLoad16NT,
    mknt SharedLoad32NT,
    mknt SharedLoadNT,
    mknt SharedStoreByteNT,
    mknt SharedStore16NT,
    mknt SharedStore32NT,
    mknt SharedStoreNT,
    keepKw .brK, keepKw .contK,
    mknt ExtCallNT,
    mknt ThrowNT, mknt RetCallNT, mknt ReturnNT,
    keepKw .ticK,
    seql [consumeTok .lCurT, tryProgNT] id]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ExpNT) =
      (
    seql [mknt EBoolAndNT,
    .rpt (seql [consumeTok .boolOrT, mknt EBoolAndNT] id) List.flatten]
    (mksubtree ExpNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl DecNT) =
      (
    seql [consumeKw .varK, mknt ShapedIdentNT,
    consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
    (mksubtree DecNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl GlobalDecNT) =
      (
    seql [consumeKw .varK, mknt ShapedIdentNT,
    consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
    (mksubtree GlobalDecNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl AssignNT) =
      (
    seql [keepIdent, consumeTok .assignT, mknt ExpNT]
    (mksubtree AssignNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl StoreNT) =
      (
    seql [consumeKw .stK, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT] (mksubtree StoreNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl StoreByteNT) =
      (
    seql [consumeKw .st8K, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT] (mksubtree StoreByteNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl Store32NT) =
      (
    seql [consumeKw .st32K, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT] (mksubtree Store32NT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl IfNT) =
      (
    seql [consumeKw .ifK, mknt ExpNT, consumeTok .lCurT,
    tryProgNT,
    tryDefault (seql [consumeKw .elseK, consumeTok .lCurT, tryProgNT] id)
    (.keywordT .skipK)]
    (mksubtree IfNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl WhileNT) =
      (
    seql [consumeKw .whileK, mknt ExpNT,
    consumeTok .lCurT, tryProgNT] (mksubtree WhileNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl CallNT) =
      (
    seql [tryDefault (choicel [keepKw .retK, mknt RetNT])
    .notT,
    keepIdent,
    consumeTok .lParT, tryDefault (mknt ArgListNT) .notT,
    consumeTok .rParT]
    (mksubtree CallNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl RetNT) =
      (
    seql [keepIdent, consumeTok .assignT]
    (mksubtree RetNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl HandleNT) =
      (
    seql [consumeKw .tryK,
    tryDefault (mknt RetNT) .notT,
    keepIdent,
    consumeTok .lParT, tryDefault (mknt ArgListNT) .notT,
    consumeTok .rParT,
    consumeKw .catchK,
    keepIdent,
    consumeTok .arrowT,
    keepIdent,
    consumeTok .lCurT, tryProgNT]
    (mksubtree HandleNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ExtCallNT) =
      (
    seql [keepFfiIdent,
    consumeTok .lParT, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT,
    consumeTok .rParT]
    (mksubtree ExtCallNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ThrowNT) =
      (
    seql [consumeKw .throwK, keepIdent, mknt ExpNT]
    (mksubtree ThrowNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ReturnNT) =
      (
    seql [consumeKw .retK, mknt ExpNT]
    (mksubtree ReturnNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl DecCallNT) =
      (
    seql [consumeKw .varK, mknt ShapedIdentNT,
    consumeTok .assignT, keepIdent,
    consumeTok .lParT, tryPeg (mknt ArgListNT),
    consumeTok .rParT, consumeTok .semiT]
    (mksubtree DecCallNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl RetCallNT) =
      (
    seql [consumeKw .retK, keepIdent,
    consumeTok .lParT, tryPeg (mknt ArgListNT),
    consumeTok .rParT]
    (mksubtree RetCallNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ArgListNT) =
      (
    seql [mknt ExpNT,
    .rpt (seql [consumeTok .commaT, mknt ExpNT] id) List.flatten]
    (mksubtree ArgListNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ParamListNT) =
      (
    seql [mknt ShapedIdentNT,
    .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
    (mksubtree ParamListNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EBoolAndNT) =
      (
    seql [mknt EEqNT,
    .rpt (seql [consumeTok .boolAndT, mknt EEqNT] id) List.flatten]
    (mksubtree EBoolAndNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EEqNT) =
      (
    seql [mknt ECmpNT,
    tryPeg (seql [mknt EqOpsNT, mknt ECmpNT] id)]
    (mksubtree EEqNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ECmpNT) =
      (
    seql [mknt ELoadNT,
    tryPeg (seql [mknt CmpOpsNT, mknt ELoadNT] id)]
    (mksubtree ECmpNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ELoadNT) =
      (
    choicel [
    seql [consumeKw .ldsK, mknt ShapeNT, mknt ELoadByteNT]
    (mksubtree ELoadNT),
    mknt ELoadByteNT]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ELoadByteNT) =
      (
    choicel [
    seql [consumeKw .ld8K, mknt ELoad32NT] (mksubtree ELoadByteNT),
    mknt ELoad32NT]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ELoad32NT) =
      (
    choicel [
    seql [consumeKw .ld32K, mknt EOrNT] (mksubtree ELoad32NT),
    mknt EOrNT]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EXorNT) =
      (
    seql [mknt EAndNT,
    .rpt (seql [keepTok .xorT, mknt EAndNT] id) List.flatten]
    (mksubtree EXorNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EOrNT) =
      (
    seql [mknt EXorNT,
    .rpt (seql [keepTok .orT, mknt EXorNT] id) List.flatten]
    (mksubtree EOrNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EAndNT) =
      (
    seql [mknt EShiftNT,
    .rpt (seql [keepTok .andT, mknt EShiftNT] id) List.flatten]
    (mksubtree EAndNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EShiftNT) =
      (
    seql [mknt EAddNT,
    .rpt (seql [mknt ShiftOpsNT, mknt EAddNT] id) List.flatten]
    (mksubtree EShiftNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EAddNT) =
      (
    seql [mknt EMulNT,
    .rpt (seql [mknt AddOpsNT, mknt EMulNT] id) List.flatten]
    (mksubtree EAddNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EMulNT) =
      (
    seql [mknt ENotNT,
    .rpt (seql [mknt MulOpsNT, mknt ENotNT] id) List.flatten]
    (mksubtree EMulNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ENotNT) =
      (
    seql [tryPeg (keepTok .notT), mknt EFieldNT]
    (mksubtree ENotNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EFieldNT) =
      (
    seql [mknt EBaseNT,
    .rpt (seql [consumeTok .dotT,
    choicel [keepNat, keepIdent]] id) List.flatten]
    (mksubtree EFieldNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EBaseNT) =
      (
    choicel [
    seql [consumeTok .lParT, mknt ExpNT, consumeTok .rParT] id,
    keepKw .trueK, keepKw .falseK,
    mknt RawStructNT, mknt NmdStructNT,
    keepKw .baseK, keepKw .biwK, keepKw .topK,
    keepInt, keepIdent]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl RawStructNT) =
      (
    seql [consumeTok .lessT, mknt ArgListNT,
    consumeTok .greaterT] (mksubtree RawStructNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl NmdStructNT) =
      (
    seql [keepIdent, consumeTok .lessT,
    mknt NmdFieldListNT, consumeTok .greaterT]
    (mksubtree NmdStructNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl NmdFieldListNT) =
      (
    seql [mknt NmdFieldNT,
    .rpt (seql [consumeTok .commaT, mknt NmdFieldNT] id) List.flatten]
    (mksubtree NmdFieldListNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl NmdFieldNT) =
      (
    seql [keepIdent,
    consumeTok .assignT,
    mknt ExpNT]
    (mksubtree NmdFieldNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ShapedIdentNT) =
      (
    choicel [
    seql [mknt ShapeNT, keepIdent] id,
    seql [.empty (mkleaf (α := Token) (β := PancakeNT) (loc := Locs)
    (.defaultShT, unknownLoc)), keepIdent] id]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ShapeNT) =
      (
    choicel [keepInt,
    seql [consumeTok .lCurT, mknt ShapeCombNT, consumeTok .rCurT] id,
    keepIdent]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ShapeCombNT) =
      (
    seql [mknt ShapeNT,
    .rpt (.seq (consumeTok .commaT) (mknt ShapeNT) (fun _ b => b))
    List.flatten]
    (mksubtree ShapeCombNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl EqOpsNT) =
      (choicel [keepTok .eqT, keepTok .neqT]) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl CmpOpsNT) =
      (
    choicel [keepTok .lessT, keepTok .geqT,
    keepTok .greaterT, keepTok .leqT, keepTok .lowerT, keepTok .higherT,
    keepTok .higheqT, keepTok .loweqT]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ShiftOpsNT) =
      (
    choicel [keepTok .lslT, keepTok .lsrT,
    keepTok .asrT, keepTok .rorT]
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl AddOpsNT) =
      (choicel [keepTok .plusT, keepTok .minusT]) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl MulOpsNT) =
      (keepTok .starT) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl SharedLoadNT) =
      (
    seql [consumeTok .notT, consumeKw .ldwK,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoadNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl SharedLoadByteNT) =
      (
    seql [consumeTok .notT, consumeKw .ld8K,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoadByteNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl SharedLoad16NT) =
      (
    seql [consumeTok .notT, consumeKw .ld16K,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoad16NT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl SharedLoad32NT) =
      (
    seql [consumeTok .notT, consumeKw .ld32K,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoad32NT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl SharedStoreNT) =
      (
    seql [consumeTok .notT, consumeKw .stwK,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStoreNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl SharedStoreByteNT) =
      (
    seql [consumeTok .notT, consumeKw .st8K,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStoreByteNT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl SharedStore16NT) =
      (
    seql [consumeTok .notT, consumeKw .st16K,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStore16NT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl SharedStore32NT) =
      (
    seql [consumeTok .notT, consumeKw .st32K,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStore32NT)
    ) ∧
    holFapply ({ pancakePeg with start := mknt FunNT }).rules (Sum.inl ExnDecNT) =
      (
    seql [consumeKw .exceptionK, keepIdent,
    consumeTok .colonT, mknt ShapeNT, consumeTok .semiT]
    (mksubtree ExnDecNT)
    )
 := by
  simp [holFapply, pancakePeg, HolFiniteMapExact.updateListEq,
    HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons,
    FUPDATE_LIST_HOL_nil, FUPDATE_HOL]

end Flapjack.Pancake.Parser
