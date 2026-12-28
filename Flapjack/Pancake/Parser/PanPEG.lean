module

public import Flapjack.Pancake.Parser.PanLexer
public import Flapjack.CakeParser.PegExec
public import Flapjack.Misc.PegLaws
public import Flapjack.FiniteMap.DomExact
public import Flapjack.Basis.Pure.MlString.Ops
public import Flapjack.HolRef

@[expose] public section

/-! `cakeml/pancake/parser/panPEGScript.sml`: the Pancake PEG grammar.

HOL's `string` (error messages) is `List HolChar`, `token` and `keyword` are the
reviewed `PanLexer` carriers, grammar trees are the generic
`Flapjack.Misc.Grammar.ParseTree` at `Locs`, and the PEG machine is the
reviewed `Flapjack.CakeParser` `PegExec` development. -/
namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Misc.Grammar
open Flapjack.CakeParser (HolKont HolEvalCase pegExec)

/-- Original `pancakeNT` (`panPEGScript.sml:15`): the Pancake nonterminals in
    source order with the original constructor names. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "pancakeNT"]
inductive PancakeNT where
  | TopDecListNT | StructNameNT | FieldNameListNT
  | FunNT | ProgNT | BlockNT | StmtNT | ExpNT
  | DecNT | GlobalDecNT | AssignNT | StoreNT | StoreByteNT | Store32NT
  | IfNT | WhileNT | CallNT | RetNT | HandleNT
  | ExtCallNT | ThrowNT | ReturnNT
  | DecCallNT | RetCallNT
  | ArgListNT
  | ParamListNT
  | EBoolAndNT | EEqNT | ECmpNT
  | ELoadNT | ELoadByteNT | ELoad32NT
  | EXorNT | EOrNT | EAndNT
  | EShiftNT | EAddNT | EMulNT | ENotNT | EFieldNT | EBaseNT
  | RawStructNT | NmdStructNT | NmdFieldListNT | NmdFieldNT
  | ShapedIdentNT | ShapeNT | ShapeCombNT
  | EqOpsNT | CmpOpsNT | ShiftOpsNT | AddOpsNT | MulOpsNT
  | SharedLoadNT | SharedLoadByteNT | SharedLoad16NT | SharedLoad32NT
  | SharedStoreNT | SharedStoreByteNT | SharedStore16NT | SharedStore32NT
  | ExnDecNT
  deriving DecidableEq, Repr

open PancakeNT

/-- Original `mknt_def` (`panPEGScript.sml:36`): a grammar's nonterminal
    reference at the `Sum.inl` injection. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "mknt_def"]
def mknt {α β γ : Type} (ntsym : PancakeNT) : PegSym α PancakeNT β γ :=
  .nt (.inl ntsym) id

/-- Original `mkleaf_def` (`panPEGScript.sml:40`): one parse-tree leaf keeping
    the token and its location. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "mkleaf_def"]
def mkleaf {α β loc : Type} (t : α × loc) : List (ParseTree α β loc) :=
  [.leaf (.tok t.1, t.2)]

/-- Original `mknode_def` (`panPEGScript.sml:44`): a nonterminal-headed parse
    tree whose span is the merged span of its children. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "mknode_def"]
def mknode {α β : Type} (x : β) (ts : List (ParseTree α β Locs)) :
    ParseTree α β Locs :=
  .node (.inl x, treeListLoc ts) ts

/-- Original `mksubtree_def` (`panPEGScript.sml:49`): a singleton list holding
    the nonterminal node. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "mksubtree_def"]
def mksubtree {α β : Type} (x : β) (ts : List (ParseTree α β Locs)) :
    List (ParseTree α β Locs) :=
  [mknode x ts]

/-- Original `consume_tok_def` (`panPEGScript.sml:54`): accept and discard one
    token; `DecidableEq` renders HOL's total equality. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "consume_tok_def"]
def consumeTok {α β γ δ : Type} [DecidableEq α] (t : α) :
    PegSym α β (List γ) δ :=
  .tok (fun x => decide (x = t)) (fun _ : α × Locs => ([] : List γ))

/-- Original `keep_tok_def` (`panPEGScript.sml:59`): accept and retain one
    token as a parse-tree leaf; `DecidableEq` renders HOL's total equality. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "keep_tok_def"]
def keepTok {α β γ δ : Type} [DecidableEq α] (t : α) :
    PegSym α β (List (ParseTree α γ Locs)) δ :=
  .tok (fun x => decide (x = t))
    (mkleaf (α := α) (β := γ) (loc := Locs))

/-- Original `consume_kw_def` (`panPEGScript.sml:64`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "consume_kw_def"]
def consumeKw {α β γ : Type} (k : Keyword) :
    PegSym Token α (List β) γ :=
  consumeTok (α := Token) (β := α) (γ := β) (δ := γ) (.keywordT k)

/-- Original `keep_kw_def` (`panPEGScript.sml:68`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "keep_kw_def"]
def keepKw {α β γ : Type} (k : Keyword) :
    PegSym Token α (List (ParseTree Token β Locs)) γ :=
  keepTok (α := Token) (β := α) (γ := β) (δ := γ) (.keywordT k)

/-- Original `keep_ident_def` (`panPEGScript.sml:72`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "keep_ident_def"]
def keepIdent {α β γ : Type} :
    PegSym Token α (List (ParseTree Token β Locs)) γ :=
  .tok (fun t => match t with | .identT _ => true | _ => false)
    (mkleaf (α := Token) (β := β) (loc := Locs))

/-- Original `keep_annot_def` (`panPEGScript.sml:78`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "keep_annot_def"]
def keepAnnot {α β γ : Type} :
    PegSym Token α (List (ParseTree Token β Locs)) γ :=
  .tok (fun t => match t with | .annotCommentT _ => true | _ => false)
    (mkleaf (α := Token) (β := β) (loc := Locs))

/-- Original `keep_ffi_ident_def` (`panPEGScript.sml:84`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "keep_ffi_ident_def"]
def keepFfiIdent {α β γ : Type} :
    PegSym Token α (List (ParseTree Token β Locs)) γ :=
  .tok (fun t => match t with | .foreignIdent _ => true | _ => false)
    (mkleaf (α := Token) (β := β) (loc := Locs))

/-- Original `keep_int_def` (`panPEGScript.sml:90`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "keep_int_def"]
def keepInt {α β γ : Type} :
    PegSym Token α (List (ParseTree Token β Locs)) γ :=
  .tok (fun t => match t with | .intT _ => true | _ => false)
    (mkleaf (α := Token) (β := β) (loc := Locs))

/-- Original `keep_nat_def` (`panPEGScript.sml:96`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "keep_nat_def"]
def keepNat {α β γ : Type} :
    PegSym Token α (List (ParseTree Token β Locs)) γ :=
  .tok (fun t => match t with
      | .intT n => decide ((0 : Int) ≤ n)
      | _ => false)
    (mkleaf (α := Token) (β := β) (loc := Locs))

/-- Original `extract_sum_def` (`panPEGScript.sml:102`): the identity on
    either side of a sum. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "extract_sum_def"]
def extractSum {α : Type} : Sum α α → α
  | .inl x => x
  | .inr x => x

/-- Original `choicel_def` (`panPEGScript.sml:106`): ordered choice over a
    list; the empty list fails through `not (empty []) []`. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "choicel_def"]
def choicel {α β γ δ : Type} :
    List (PegSym α β (List γ) δ) → PegSym α β (List γ) δ
  | [] => .not (.empty ([] : List γ)) ([] : List γ)
  | h :: t => .choice h (choicel t) extractSum

/-- Original `pegf_def` (`panPEGScript.sml:111`): sequence with an empty
    second value, keeping the first through `f`. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "pegf_def"]
def pegf {α β γ δ : Type} (s : PegSym α β (List γ) δ)
    (f : List γ → List γ) : PegSym α β (List γ) δ :=
  .seq s (.empty ([] : List γ)) (fun l1 _ => f l1)

/-- Original `seql_def` (`panPEGScript.sml:115`): sequence a list of
    expressions with `FOLDR` and list append, then apply `f`. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "seql_def"]
def seql {α β γ δ : Type} (l : List (PegSym α β (List γ) δ))
    (f : List γ → List γ) : PegSym α β (List γ) δ :=
  pegf (l.foldr (fun p acc => .seq p acc (fun a b : List γ => a ++ b))
    (.empty ([] : List γ))) f

/-- Original `try_def` (`panPEGScript.sml:119`): try `s`, otherwise return the
    empty match. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "try_def"]
def tryPeg {α β γ δ : Type} (s : PegSym α β (List γ) δ) :
    PegSym α β (List γ) δ :=
  choicel [s, .empty ([] : List γ)]

/-- Original `try_default_def` (`panPEGScript.sml:124`): try `s`, otherwise
    return a single default-token leaf at `unknown_loc`. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "try_default_def"]
def tryDefault {α β γ δ : Type} {ε : Type}
    (s : PegSym α β (List (ParseTree γ δ Locs)) ε) (t : γ) :
    PegSym α β (List (ParseTree γ δ Locs)) ε :=
  choicel [s, .empty (mkleaf (α := γ) (β := δ) (loc := Locs) (t, unknownLoc))]

/-- Original `try_ProgNT_def` (`panPEGScript.sml:129`): a closing brace as a
    single `Skip` node, or a `ProgNT`. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "try_ProgNT_def"]
def tryProgNT {α : Type} :
    PegSym Token PancakeNT
      (List (ParseTree Token PancakeNT Locs)) α :=
  choicel [
    seql [consumeTok .rCurT,
      .empty (mkleaf (α := Token) (β := PancakeNT) (loc := Locs)
        (.keywordT .skipK, unknownLoc))] (mksubtree ProgNT),
    mknt ProgNT
  ]

/-- Original `pancake_peg_def` (`panPEGScript.sml:137`): the Pancake grammar.
    HOL's `FEMPTY |++ [...]` is `HolFiniteMapExact.updateListEq`, error strings
    are `List HolChar` literals through `ofString`/`explode`, `FLAT` is
    `List.flatten`, `I` is `id`, and HOL's `flip K` action is `fun _ b => b`. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "pancake_peg_def"]
def pancakePeg :
    Peg Token PancakeNT
      (List (ParseTree Token PancakeNT Locs)) (List HolChar) where
  start := mknt TopDecListNT
  anyEof := (ofString "Didn't expect an EOF").explode
  tokFalse := (ofString "Failed to see expected token").explode
  tokEof := (ofString "Failed to see expected token; saw EOF instead").explode
  notFail := (ofString "Not combinator failed").explode
  rules := HolFiniteMapExact.empty.updateListEq [
    (Sum.inl TopDecListNT, choicel [
      .not (.any (fun _ : Token × Locs => mksubtree TopDecListNT []))
        (mksubtree TopDecListNT []),
      seql [mknt FunNT, mknt TopDecListNT] (mksubtree TopDecListNT),
      seql [mknt GlobalDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
      seql [mknt ExnDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
      seql [mknt StructNameNT, mknt TopDecListNT] (mksubtree TopDecListNT),
      seql [keepAnnot, mknt TopDecListNT] (mksubtree TopDecListNT)]),
    (Sum.inl StructNameNT, seql [consumeKw .namedK, keepIdent,
      consumeTok .lCurT, mknt FieldNameListNT, consumeTok .rCurT]
      (mksubtree StructNameNT)),
    (Sum.inl FieldNameListNT, seql [mknt ShapedIdentNT,
      .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
      (mksubtree FieldNameListNT)),
    (Sum.inl FunNT, seql [tryDefault (keepKw .inlineK) .noinlineT,
      tryDefault (keepKw .exportK) .staticT,
      consumeKw .funK,
      mknt ShapedIdentNT,
      consumeTok .lParT,
      choicel [mknt ParamListNT, .empty (mksubtree ParamListNT [])],
      consumeTok .rParT,
      consumeTok .lCurT,
      tryProgNT]
      (mksubtree FunNT)),
    (Sum.inl ParamListNT, seql [mknt ShapedIdentNT,
      .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
      (mksubtree ParamListNT)),
    (Sum.inl ProgNT, choicel [
      seql [mknt BlockNT, mknt ProgNT] (mksubtree ProgNT),
      seql [mknt DecCallNT, tryProgNT] (mksubtree DecCallNT),
      seql [mknt DecNT, tryProgNT] (mksubtree DecNT),
      seql [keepAnnot, mknt ProgNT] (mksubtree ProgNT),
      seql [mknt StmtNT, consumeTok .semiT, mknt ProgNT] (mksubtree ProgNT),
      consumeTok .rCurT]),
    (Sum.inl BlockNT, choicel [mknt HandleNT, mknt IfNT, mknt WhileNT]),
    (Sum.inl StmtNT, choicel [keepKw .skipK,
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
      seql [consumeTok .lCurT, tryProgNT] id]),
    (Sum.inl DecCallNT, seql [consumeKw .varK, mknt ShapedIdentNT,
      consumeTok .assignT, keepIdent,
      consumeTok .lParT, tryPeg (mknt ArgListNT),
      consumeTok .rParT, consumeTok .semiT]
      (mksubtree DecCallNT)),
    (Sum.inl DecNT, seql [consumeKw .varK, mknt ShapedIdentNT,
      consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
      (mksubtree DecNT)),
    (Sum.inl GlobalDecNT, seql [consumeKw .varK, mknt ShapedIdentNT,
      consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
      (mksubtree GlobalDecNT)),
    (Sum.inl ExnDecNT, seql [consumeKw .exceptionK, keepIdent,
      consumeTok .colonT, mknt ShapeNT, consumeTok .semiT]
      (mksubtree ExnDecNT)),
    (Sum.inl AssignNT, seql [keepIdent, consumeTok .assignT, mknt ExpNT]
      (mksubtree AssignNT)),
    (Sum.inl StoreNT, seql [consumeKw .stK, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT] (mksubtree StoreNT)),
    (Sum.inl StoreByteNT, seql [consumeKw .st8K, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT] (mksubtree StoreByteNT)),
    (Sum.inl Store32NT, seql [consumeKw .st32K, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT] (mksubtree Store32NT)),
    (Sum.inl IfNT, seql [consumeKw .ifK, mknt ExpNT, consumeTok .lCurT,
      tryProgNT,
      tryDefault (seql [consumeKw .elseK, consumeTok .lCurT, tryProgNT] id)
        (.keywordT .skipK)]
      (mksubtree IfNT)),
    (Sum.inl WhileNT, seql [consumeKw .whileK, mknt ExpNT,
      consumeTok .lCurT, tryProgNT] (mksubtree WhileNT)),
    (Sum.inl CallNT, seql [tryDefault (choicel [keepKw .retK, mknt RetNT])
        .notT,
      keepIdent,
      consumeTok .lParT, tryDefault (mknt ArgListNT) .notT,
      consumeTok .rParT]
      (mksubtree CallNT)),
    (Sum.inl RetNT, seql [keepIdent, consumeTok .assignT]
      (mksubtree RetNT)),
    (Sum.inl HandleNT, seql [consumeKw .tryK,
      tryDefault (mknt RetNT) .notT,
      keepIdent,
      consumeTok .lParT, tryDefault (mknt ArgListNT) .notT,
      consumeTok .rParT,
      consumeKw .catchK,
      keepIdent,
      consumeTok .arrowT,
      keepIdent,
      consumeTok .lCurT, tryProgNT]
      (mksubtree HandleNT)),
    (Sum.inl ExtCallNT, seql [keepFfiIdent,
      consumeTok .lParT, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT,
      consumeTok .rParT]
      (mksubtree ExtCallNT)),
    (Sum.inl ThrowNT, seql [consumeKw .throwK, keepIdent, mknt ExpNT]
      (mksubtree ThrowNT)),
    (Sum.inl RetCallNT, seql [consumeKw .retK, keepIdent,
      consumeTok .lParT, tryPeg (mknt ArgListNT),
      consumeTok .rParT]
      (mksubtree RetCallNT)),
    (Sum.inl ReturnNT, seql [consumeKw .retK, mknt ExpNT]
      (mksubtree ReturnNT)),
    (Sum.inl ArgListNT, seql [mknt ExpNT,
      .rpt (seql [consumeTok .commaT, mknt ExpNT] id) List.flatten]
      (mksubtree ArgListNT)),
    (Sum.inl ExpNT, seql [mknt EBoolAndNT,
      .rpt (seql [consumeTok .boolOrT, mknt EBoolAndNT] id) List.flatten]
      (mksubtree ExpNT)),
    (Sum.inl EBoolAndNT, seql [mknt EEqNT,
      .rpt (seql [consumeTok .boolAndT, mknt EEqNT] id) List.flatten]
      (mksubtree EBoolAndNT)),
    (Sum.inl EEqNT, seql [mknt ECmpNT,
      tryPeg (seql [mknt EqOpsNT, mknt ECmpNT] id)]
      (mksubtree EEqNT)),
    (Sum.inl ECmpNT, seql [mknt ELoadNT,
      tryPeg (seql [mknt CmpOpsNT, mknt ELoadNT] id)]
      (mksubtree ECmpNT)),
    (Sum.inl ELoadNT, choicel [
      seql [consumeKw .ldsK, mknt ShapeNT, mknt ELoadByteNT]
        (mksubtree ELoadNT),
      mknt ELoadByteNT]),
    (Sum.inl ELoadByteNT, choicel [
      seql [consumeKw .ld8K, mknt ELoad32NT] (mksubtree ELoadByteNT),
      mknt ELoad32NT]),
    (Sum.inl ELoad32NT, choicel [
      seql [consumeKw .ld32K, mknt EOrNT] (mksubtree ELoad32NT),
      mknt EOrNT]),
    (Sum.inl EOrNT, seql [mknt EXorNT,
      .rpt (seql [keepTok .orT, mknt EXorNT] id) List.flatten]
      (mksubtree EOrNT)),
    (Sum.inl EXorNT, seql [mknt EAndNT,
      .rpt (seql [keepTok .xorT, mknt EAndNT] id) List.flatten]
      (mksubtree EXorNT)),
    (Sum.inl EAndNT, seql [mknt EShiftNT,
      .rpt (seql [keepTok .andT, mknt EShiftNT] id) List.flatten]
      (mksubtree EAndNT)),
    (Sum.inl EShiftNT, seql [mknt EAddNT,
      .rpt (seql [mknt ShiftOpsNT, mknt EAddNT] id) List.flatten]
      (mksubtree EShiftNT)),
    (Sum.inl EAddNT, seql [mknt EMulNT,
      .rpt (seql [mknt AddOpsNT, mknt EMulNT] id) List.flatten]
      (mksubtree EAddNT)),
    (Sum.inl EMulNT, seql [mknt ENotNT,
      .rpt (seql [mknt MulOpsNT, mknt ENotNT] id) List.flatten]
      (mksubtree EMulNT)),
    (Sum.inl ENotNT, seql [tryPeg (keepTok .notT), mknt EFieldNT]
      (mksubtree ENotNT)),
    (Sum.inl EFieldNT, seql [mknt EBaseNT,
      .rpt (seql [consumeTok .dotT,
        choicel [keepNat, keepIdent]] id) List.flatten]
      (mksubtree EFieldNT)),
    (Sum.inl EBaseNT, choicel [
      seql [consumeTok .lParT, mknt ExpNT, consumeTok .rParT] id,
      keepKw .trueK, keepKw .falseK,
      mknt RawStructNT, mknt NmdStructNT,
      keepKw .baseK, keepKw .biwK, keepKw .topK,
      keepInt, keepIdent]),
    (Sum.inl RawStructNT, seql [consumeTok .lessT, mknt ArgListNT,
      consumeTok .greaterT] (mksubtree RawStructNT)),
    (Sum.inl NmdStructNT, seql [keepIdent, consumeTok .lessT,
      mknt NmdFieldListNT, consumeTok .greaterT]
      (mksubtree NmdStructNT)),
    (Sum.inl NmdFieldListNT, seql [mknt NmdFieldNT,
      .rpt (seql [consumeTok .commaT, mknt NmdFieldNT] id) List.flatten]
      (mksubtree NmdFieldListNT)),
    (Sum.inl NmdFieldNT, seql [keepIdent,
      consumeTok .assignT,
      mknt ExpNT]
      (mksubtree NmdFieldNT)),
    (Sum.inl ShapedIdentNT, choicel [
      seql [mknt ShapeNT, keepIdent] id,
      seql [.empty (mkleaf (α := Token) (β := PancakeNT) (loc := Locs)
          (.defaultShT, unknownLoc)), keepIdent] id]),
    (Sum.inl ShapeNT, choicel [keepInt,
      seql [consumeTok .lCurT, mknt ShapeCombNT, consumeTok .rCurT] id,
      keepIdent]),
    (Sum.inl ShapeCombNT, seql [mknt ShapeNT,
      .rpt (.seq (consumeTok .commaT) (mknt ShapeNT) (fun _ b => b))
        List.flatten]
      (mksubtree ShapeCombNT)),
    (Sum.inl EqOpsNT, choicel [keepTok .eqT, keepTok .neqT]),
    (Sum.inl CmpOpsNT, choicel [keepTok .lessT, keepTok .geqT,
      keepTok .greaterT, keepTok .leqT, keepTok .lowerT, keepTok .higherT,
      keepTok .higheqT, keepTok .loweqT]),
    (Sum.inl ShiftOpsNT, choicel [keepTok .lslT, keepTok .lsrT,
      keepTok .asrT, keepTok .rorT]),
    (Sum.inl AddOpsNT, choicel [keepTok .plusT, keepTok .minusT]),
    (Sum.inl MulOpsNT, keepTok .starT),
    (Sum.inl SharedLoadNT, seql [consumeTok .notT, consumeKw .ldwK,
      keepIdent, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedLoadNT)),
    (Sum.inl SharedLoadByteNT, seql [consumeTok .notT, consumeKw .ld8K,
      keepIdent, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedLoadByteNT)),
    (Sum.inl SharedLoad16NT, seql [consumeTok .notT, consumeKw .ld16K,
      keepIdent, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedLoad16NT)),
    (Sum.inl SharedLoad32NT, seql [consumeTok .notT, consumeKw .ld32K,
      keepIdent, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedLoad32NT)),
    (Sum.inl SharedStoreNT, seql [consumeTok .notT, consumeKw .stwK,
      mknt ExpNT, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedStoreNT)),
    (Sum.inl SharedStoreByteNT, seql [consumeTok .notT, consumeKw .st8K,
      mknt ExpNT, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedStoreByteNT)),
    (Sum.inl SharedStore16NT, seql [consumeTok .notT, consumeKw .st16K,
      mknt ExpNT, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedStore16NT)),
    (Sum.inl SharedStore32NT, seql [consumeTok .notT, consumeKw .st32K,
      mknt ExpNT, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedStore32NT))
  ]

/-- Original `FDOM_pancake_peg` (`panPEGScript.sml:413`): the grammar's rule
    keys, computed from the `FEMPTY |++ [...]` table. HOL's `FDOM` is the
    reviewed `HolFiniteMapExact.dom`; the literal lists the 62 keys in the
    typed capture order. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "FDOM_pancake_peg"]
theorem FDOM_pancake_peg :
    pancakePeg.rules.dom =
      {Sum.inl SharedStore32NT, Sum.inl SharedStore16NT,
        Sum.inl SharedStoreByteNT, Sum.inl SharedStoreNT,
        Sum.inl SharedLoad32NT, Sum.inl SharedLoad16NT,
        Sum.inl SharedLoadByteNT, Sum.inl SharedLoadNT,
        Sum.inl MulOpsNT, Sum.inl AddOpsNT, Sum.inl ShiftOpsNT,
        Sum.inl CmpOpsNT, Sum.inl EqOpsNT, Sum.inl ShapeCombNT,
        Sum.inl ShapeNT, Sum.inl ShapedIdentNT, Sum.inl NmdFieldNT,
        Sum.inl NmdFieldListNT, Sum.inl NmdStructNT, Sum.inl RawStructNT,
        Sum.inl EBaseNT, Sum.inl EFieldNT, Sum.inl ENotNT,
        Sum.inl EMulNT, Sum.inl EAddNT, Sum.inl EShiftNT,
        Sum.inl EAndNT, Sum.inl EXorNT, Sum.inl EOrNT,
        Sum.inl ELoad32NT, Sum.inl ELoadByteNT, Sum.inl ELoadNT,
        Sum.inl ECmpNT, Sum.inl EEqNT, Sum.inl EBoolAndNT,
        Sum.inl ExpNT, Sum.inl ArgListNT, Sum.inl ReturnNT,
        Sum.inl RetCallNT, Sum.inl ThrowNT, Sum.inl ExtCallNT,
        Sum.inl HandleNT, Sum.inl RetNT, Sum.inl CallNT,
        Sum.inl WhileNT, Sum.inl IfNT, Sum.inl Store32NT,
        Sum.inl StoreByteNT, Sum.inl StoreNT, Sum.inl AssignNT,
        Sum.inl ExnDecNT, Sum.inl GlobalDecNT, Sum.inl DecNT,
        Sum.inl DecCallNT, Sum.inl StmtNT, Sum.inl BlockNT,
        Sum.inl ProgNT, Sum.inl ParamListNT, Sum.inl FunNT,
        Sum.inl FieldNameListNT, Sum.inl StructNameNT,
        Sum.inl TopDecListNT} := by
  simp only [pancakePeg, dom_updateListEq]
  ext key
  simp only [HolFiniteMapExact.dom, HolFiniteMapExact.empty,
    List.map_cons, List.map_nil, Set.mem_union, Set.mem_insert_iff,
    Set.mem_ofPred_eq, ne_eq, List.mem_cons, List.not_mem_nil, not_true,
    false_or]
  rcases key with x | n
  · cases x
    all_goals simp
  · simp

/-- Original `parse_statement_def` (`panPEGScript.sml:475`): parse one
    statement and keep the single tree when all input was consumed. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "parse_statement_def"]
noncomputable def parseStatement (s : List (Token × Locs)) :
    Option (ParseTree Token PancakeNT Locs) :=
  match pegExec pancakePeg (mknt ProgNT) s [] none [] .done .failed with
  | .result (.success [] [e] _) => some e
  | _ => none

/-- Original `parse_def` (`panPEGScript.sml:482`): run the PEG on the top-level
    declaration list and report parse errors. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "parse_def"]
noncomputable def parse (s : List (Token × Locs)) :
    Sum (ParseTree Token PancakeNT Locs) (List (MlString × Locs)) :=
  match pegExec pancakePeg (mknt TopDecListNT) s [] none [] .done .failed with
  | .result (.success [] [e] _) => .inl e
  | .result (.success _ _ _) =>
      .inr [(ofString "Parser could not consume all tokens", unknownLoc)]
  | .result (.failure loc msg) => .inr [(MlString.implode msg, loc)]
  | .looped =>
      .inr [(ofString "PEG execution looped during parsing", unknownLoc)]
  | _ => .inr [(ofString "Unknown error during parsing", unknownLoc)]

end Flapjack.Pancake.Parser
