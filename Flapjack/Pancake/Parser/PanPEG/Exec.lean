module

public import Flapjack.Pancake.Parser.PanPEG

@[expose] public section

/-! `cakeml/pancake/parser/panPEGScript.sml`: the computed execution equations
for every Pancake nonterminal (`pancake_exec_thm`). -/
namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.Misc.Grammar
open Flapjack.CakeParser (pegExec HolKont HolEvalCase)
open PancakeNT

/-- Original `pancake_exec_thm` (`panPEGScript.sml:468`): one `peg_exec`
    equation per `pancakeNT` constructor, expanding each nonterminal to its
    rule with the `appf1 nfn k` continuation. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "pancake_exec_thm"]
theorem pancakeExecThm
    (nfn : List (ParseTree Token PancakeNT Locs) →
      List (ParseTree Token PancakeNT Locs))
    (i : List (Token × Locs))
    (r : List (Option (List (ParseTree Token PancakeNT Locs))))
    (eo : Option (Locs × List HolChar))
    (errs : List (Locs × List HolChar))
    (k fk : HolKont Token PancakeNT
      (List (ParseTree Token PancakeNT Locs)) (List HolChar)) :
      pegExec pancakePeg (.nt (.inl TopDecListNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [
    .not (.any (fun _ : Token × Locs => mksubtree TopDecListNT []))
    (mksubtree TopDecListNT []),
    seql [mknt FunNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [mknt GlobalDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [mknt ExnDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [mknt StructNameNT, mknt TopDecListNT] (mksubtree TopDecListNT),
    seql [keepAnnot, mknt TopDecListNT] (mksubtree TopDecListNT)]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl StructNameNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .namedK, keepIdent,
    consumeTok .lCurT, mknt FieldNameListNT, consumeTok .rCurT]
    (mksubtree StructNameNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl FieldNameListNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt ShapedIdentNT,
    .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
    (mksubtree FieldNameListNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl FunNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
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
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ProgNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [
    seql [mknt BlockNT, mknt ProgNT] (mksubtree ProgNT),
    seql [mknt DecCallNT, tryProgNT] (mksubtree DecCallNT),
    seql [mknt DecNT, tryProgNT] (mksubtree DecNT),
    seql [keepAnnot, mknt ProgNT] (mksubtree ProgNT),
    seql [mknt StmtNT, consumeTok .semiT, mknt ProgNT] (mksubtree ProgNT),
    consumeTok .rCurT]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl BlockNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [mknt HandleNT, mknt IfNT, mknt WhileNT]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl StmtNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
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
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ExpNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt EBoolAndNT,
    .rpt (seql [consumeTok .boolOrT, mknt EBoolAndNT] id) List.flatten]
    (mksubtree ExpNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl DecNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .varK, mknt ShapedIdentNT,
    consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
    (mksubtree DecNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl GlobalDecNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .varK, mknt ShapedIdentNT,
    consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
    (mksubtree GlobalDecNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl AssignNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [keepIdent, consumeTok .assignT, mknt ExpNT]
    (mksubtree AssignNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl StoreNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .stK, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT] (mksubtree StoreNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl StoreByteNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .st8K, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT] (mksubtree StoreByteNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl Store32NT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .st32K, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT] (mksubtree Store32NT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl IfNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .ifK, mknt ExpNT, consumeTok .lCurT,
    tryProgNT,
    tryDefault (seql [consumeKw .elseK, consumeTok .lCurT, tryProgNT] id)
    (.keywordT .skipK)]
    (mksubtree IfNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl WhileNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .whileK, mknt ExpNT,
    consumeTok .lCurT, tryProgNT] (mksubtree WhileNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl CallNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [tryDefault (choicel [keepKw .retK, mknt RetNT])
    .notT,
    keepIdent,
    consumeTok .lParT, tryDefault (mknt ArgListNT) .notT,
    consumeTok .rParT]
    (mksubtree CallNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl RetNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [keepIdent, consumeTok .assignT]
    (mksubtree RetNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl HandleNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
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
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ExtCallNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [keepFfiIdent,
    consumeTok .lParT, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT,
    consumeTok .commaT, mknt ExpNT,
    consumeTok .rParT]
    (mksubtree ExtCallNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ThrowNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .throwK, keepIdent, mknt ExpNT]
    (mksubtree ThrowNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ReturnNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .retK, mknt ExpNT]
    (mksubtree ReturnNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl DecCallNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .varK, mknt ShapedIdentNT,
    consumeTok .assignT, keepIdent,
    consumeTok .lParT, tryPeg (mknt ArgListNT),
    consumeTok .rParT, consumeTok .semiT]
    (mksubtree DecCallNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl RetCallNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .retK, keepIdent,
    consumeTok .lParT, tryPeg (mknt ArgListNT),
    consumeTok .rParT]
    (mksubtree RetCallNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ArgListNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt ExpNT,
    .rpt (seql [consumeTok .commaT, mknt ExpNT] id) List.flatten]
    (mksubtree ArgListNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ParamListNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt ShapedIdentNT,
    .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
    (mksubtree ParamListNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EBoolAndNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt EEqNT,
    .rpt (seql [consumeTok .boolAndT, mknt EEqNT] id) List.flatten]
    (mksubtree EBoolAndNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EEqNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt ECmpNT,
    tryPeg (seql [mknt EqOpsNT, mknt ECmpNT] id)]
    (mksubtree EEqNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ECmpNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt ELoadNT,
    tryPeg (seql [mknt CmpOpsNT, mknt ELoadNT] id)]
    (mksubtree ECmpNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ELoadNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [
    seql [consumeKw .ldsK, mknt ShapeNT, mknt ELoadByteNT]
    (mksubtree ELoadNT),
    mknt ELoadByteNT]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ELoadByteNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [
    seql [consumeKw .ld8K, mknt ELoad32NT] (mksubtree ELoadByteNT),
    mknt ELoad32NT]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ELoad32NT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [
    seql [consumeKw .ld32K, mknt EOrNT] (mksubtree ELoad32NT),
    mknt EOrNT]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EXorNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt EAndNT,
    .rpt (seql [keepTok .xorT, mknt EAndNT] id) List.flatten]
    (mksubtree EXorNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EOrNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt EXorNT,
    .rpt (seql [keepTok .orT, mknt EXorNT] id) List.flatten]
    (mksubtree EOrNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EAndNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt EShiftNT,
    .rpt (seql [keepTok .andT, mknt EShiftNT] id) List.flatten]
    (mksubtree EAndNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EShiftNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt EAddNT,
    .rpt (seql [mknt ShiftOpsNT, mknt EAddNT] id) List.flatten]
    (mksubtree EShiftNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EAddNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt EMulNT,
    .rpt (seql [mknt AddOpsNT, mknt EMulNT] id) List.flatten]
    (mksubtree EAddNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EMulNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt ENotNT,
    .rpt (seql [mknt MulOpsNT, mknt ENotNT] id) List.flatten]
    (mksubtree EMulNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ENotNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [tryPeg (keepTok .notT), mknt EFieldNT]
    (mksubtree ENotNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EFieldNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt EBaseNT,
    .rpt (seql [consumeTok .dotT,
    choicel [keepNat, keepIdent]] id) List.flatten]
    (mksubtree EFieldNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EBaseNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [
    seql [consumeTok .lParT, mknt ExpNT, consumeTok .rParT] id,
    keepKw .trueK, keepKw .falseK,
    mknt RawStructNT, mknt NmdStructNT,
    keepKw .baseK, keepKw .biwK, keepKw .topK,
    keepInt, keepIdent]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl RawStructNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeTok .lessT, mknt ArgListNT,
    consumeTok .greaterT] (mksubtree RawStructNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl NmdStructNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [keepIdent, consumeTok .lessT,
    mknt NmdFieldListNT, consumeTok .greaterT]
    (mksubtree NmdStructNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl NmdFieldListNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt NmdFieldNT,
    .rpt (seql [consumeTok .commaT, mknt NmdFieldNT] id) List.flatten]
    (mksubtree NmdFieldListNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl NmdFieldNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [keepIdent,
    consumeTok .assignT,
    mknt ExpNT]
    (mksubtree NmdFieldNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ShapedIdentNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [
    seql [mknt ShapeNT, keepIdent] id,
    seql [.empty (mkleaf (α := Token) (β := PancakeNT) (loc := Locs)
    (.defaultShT, unknownLoc)), keepIdent] id]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ShapeNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [keepInt,
    seql [consumeTok .lCurT, mknt ShapeCombNT, consumeTok .rCurT] id,
    keepIdent]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ShapeCombNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [mknt ShapeNT,
    .rpt (.seq (consumeTok .commaT) (mknt ShapeNT) (fun _ b => b))
    List.flatten]
    (mksubtree ShapeCombNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl EqOpsNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (choicel [keepTok .eqT, keepTok .neqT]) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl CmpOpsNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [keepTok .lessT, keepTok .geqT,
    keepTok .greaterT, keepTok .leqT, keepTok .lowerT, keepTok .higherT,
    keepTok .higheqT, keepTok .loweqT]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ShiftOpsNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [keepTok .lslT, keepTok .lsrT,
    keepTok .asrT, keepTok .rorT]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl AddOpsNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    choicel [keepTok .plusT, keepTok .minusT]
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl MulOpsNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (keepTok .starT) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl SharedLoadNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeTok .notT, consumeKw .ldwK,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoadNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl SharedLoadByteNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeTok .notT, consumeKw .ld8K,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoadByteNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl SharedLoad16NT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeTok .notT, consumeKw .ld16K,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoad16NT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl SharedLoad32NT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeTok .notT, consumeKw .ld32K,
    keepIdent, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedLoad32NT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl SharedStoreNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeTok .notT, consumeKw .stwK,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStoreNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl SharedStoreByteNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeTok .notT, consumeKw .st8K,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStoreByteNT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl SharedStore16NT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeTok .notT, consumeKw .st16K,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStore16NT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl SharedStore32NT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeTok .notT, consumeKw .st32K,
    mknt ExpNT, consumeTok .commaT, mknt ExpNT]
    (mksubtree SharedStore32NT)
      ) i r eo errs (.appf1 nfn k) fk ∧
      pegExec pancakePeg (.nt (.inl ExnDecNT) nfn) i r eo errs k fk =
        pegExec pancakePeg (
    seql [consumeKw .exceptionK, keepIdent,
    consumeTok .colonT, mknt ShapeNT, consumeTok .semiT]
    (mksubtree ExnDecNT)
      ) i r eo errs (.appf1 nfn k) fk := by
  simp only [Flapjack.CakeParser.pegNtThm]
  simp [pancakePeg, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL]

end Flapjack.Pancake.Parser
