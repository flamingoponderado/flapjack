module

public import Flapjack.CakeParser.PegCml
public import Flapjack.CakeParser.Grammar
public import Flapjack.Basis.Pure.MlString.Ops
public import Flapjack.FiniteMap.DomExact

@[expose] public section

/-! `cakeml/compiler/parsing/cmlPEGScript.sml`: the named sub-grammars of the
CakeML PEG that `cmlPEG`'s rules table refers to.  HOL's `mkNT` overload is the
`INL` injection (`mkNT` below), `«…»` string literals are `ofString`, HOL's
`isUpper`/`isAlpha` on a `strsub` character are `isUpperChar`/`isAlphaChar`,
HOL's Bool negation `¬` is `!` and its implication `⇒` is `!a || b`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString Flapjack.CakeParser.Grammar

/-- HOL's `mkNT` overload (`gramScript.sml:234`): `INL : MMLnonT -> NT`. -/
abbrev mkNT (n : Nonterminal) : Sum Nonterminal Nat := Sum.inl n

/-- Original `peg_UQConstructorName_def` (`cmlPEGScript.sml:115`): an uppercase
    alphabetic constructor name; HOL's option monad is `Option.bind` and
    `assert b` is `if b then some () else none`. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg_UQConstructorName_def"]
noncomputable def pegUQConstructorName {ε : Type} :
    PegSym Token Nonterminal (List (ParseTree Token Nonterminal Locs)) ε :=
  .tok (fun t => (destAlphaT t).bind (fun s =>
      if s ≠ ofString "" ∧ isUpperChar (strsub s 0) then some () else none) = some ())
    (fun t => bindNT .nUQConstructorName (mktokLf t))

/-- Original `peg_TypeDec_def` (`cmlPEGScript.sml:130`): a datatype declaration
    chain. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg_TypeDec_def"]
def pegTypeDec {ε : Type} :
    PegSym Token Nonterminal (List (ParseTree Token Nonterminal Locs)) ε :=
  .seq (tokeq .datatypeT)
    (pegLinfix (mkNT .nDtypeDecls) (pnt .nDtypeDecl) (tokeq .andT))
    (fun l1 l2 => bindNT .nTypeDec (l1 ++ l2))

/-- Original `peg_V_def` (`cmlPEGScript.sml:138`): a variable name, excluding
    the reserved words and uppercase identifiers. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg_V_def"]
noncomputable def pegV {ε : Type} :
    PegSym Token Nonterminal (List (ParseTree Token Nonterminal Locs)) ε :=
  choicelCml [
    .tok (fun t => (destAlphaT t).bind (fun s =>
        if s ∉ ({ofString "before", ofString "div", ofString "mod", ofString "o"} : Set _) ∧
            s ≠ ofString "" ∧ !isUpperChar (strsub s 0) then some () else none) = some ())
      (fun t => bindNT .nV (mktokLf t)),
    pegfCml (tokSymP (fun s => validPrefixSym (MlString.explode s))) (bindNT .nV)]

/-- Original `peg_longV_def` (`cmlPEGScript.sml:149`): a qualified variable
    name. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg_longV_def"]
noncomputable def pegLongV {ε : Type} :
    PegSym Token Nonterminal (List (ParseTree Token Nonterminal Locs)) ε :=
  .tok (fun t => (destLongidT t).bind (fun p =>
      if p.2 ≠ ofString "" ∧ (!isAlphaChar (strsub p.2 0) || !isUpperChar (strsub p.2 0))
      then some () else none) = some ())
    (fun t => bindNT .nFQV (mktokLf t))

/-- Original `peg_EbaseParenFn_def` (`cmlPEGScript.sml:160`): the parse-tree
    action for a parenthesised expression; HOL's `destLf`/`destTOK` are
    `destLf`/`destTokSym`. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg_EbaseParenFn_def"]
def pegEbaseParenFn :
    List (ParseTree Token Nonterminal Locs) → List (ParseTree Token Nonterminal Locs)
  | [lp, es, rp] => [mkNd (mkNT .nEbase) [lp, mkNd (mkNT .nEseq) [es], rp]]
  | [lp, e, sep, es, rp] =>
    match destLf sep with
    | none => []
    | some t =>
      match destTokSym t with
      | none => []
      | some t =>
        if t = .commaT then
          [mkNd (mkNT .nEbase)
            [mkNd (mkNT .nEtuple) [lp, mkNd (mkNT .nElist2) [e, sep, es], rp]]]
        else
          [mkNd (mkNT .nEbase) [lp, mkNd (mkNT .nEseq) [e, sep, es], rp]]
  | _ => []

/-- Original `peg_EbaseParen_def` (`cmlPEGScript.sml:188`): a parenthesised
    expression, unit or sequence. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg_EbaseParen_def"]
def pegEbaseParen {ε : Type} :
    PegSym Token Nonterminal (List (ParseTree Token Nonterminal Locs)) ε :=
  seqlCml [tokeq .lparT, pnt .nE,
           choicelCml [tokeq .rparT,
                       seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
                       seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]]
    pegEbaseParenFn

/-- Original `peg_StructName_def` (`cmlPEGScript.sml:196`): a nonempty
    alphabetic structure name. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg_StructName_def"]
def pegStructName {ε : Type} :
    PegSym Token Nonterminal (List (ParseTree Token Nonterminal Locs)) ε :=
  .tok (fun t => (destAlphaT t).bind (fun s =>
      if s ≠ ofString "" then some () else none) = some ())
    (fun t => bindNT .nStructName (mktokLf t))

/-- Original `ptPapply0_def` (`cmlPEGScript.sml:200`): build the `nPConApp`
    chain of a constructor application's arguments. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "ptPapply0_def"]
def ptPapply0 {α : Type} (c : ParseTree α Nonterminal Locs) :
    List (ParseTree α Nonterminal Locs) → List (ParseTree α Nonterminal Locs)
  | [] => []
  | [pb_pt] => bindNT .nPapp [c, pb_pt]
  | pb :: pbs => ptPapply0 (bindNT0 .nPConApp [c, pb]) pbs

/-- Original `ptPapply_def` (`cmlPEGScript.sml:205`): the `nPapp` node for a
    constructor applied to its arguments. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "ptPapply_def"]
def ptPapply {α : Type} :
    List (ParseTree α Nonterminal Locs) → List (ParseTree α Nonterminal Locs)
  | [] => []
  | [_] => []
  | c :: rest => ptPapply0 (bindNT0 .nPConApp [c]) rest

theorem ptPapply0_cons_cons {α : Type} (c x y : ParseTree α Nonterminal Locs)
    (rest : List (ParseTree α Nonterminal Locs)) :
    ptPapply0 c (x :: y :: rest) =
      ptPapply0 (bindNT0 .nPConApp [c, x]) (y :: rest) := by
  simp [ptPapply0]

/-- Original `ptPapply0_FOLDL` (`pegCompleteScript.sml:2049`): the `nPConApp`
    chain built by `ptPapply0` over a list appended to a final argument is the
    left fold of `bindNT0 nPConApp` followed by the `nPapp` node. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ptPapply0_FOLDL"]
theorem ptPapply0_foldl {α : Type} (l : List (ParseTree α Nonterminal Locs))
    (a pt : ParseTree α Nonterminal Locs) :
    ptPapply0 a (l ++ [pt]) =
      [bindNT0 .nPapp
        [l.foldl (fun pcpt bpt => bindNT0 .nPConApp [pcpt, bpt]) a, pt]] := by
  induction l generalizing a with
  | nil => simp [ptPapply0, bindNT]
  | cons x xs ih =>
    rw [List.cons_append]
    cases xs with
    | nil =>
      rw [List.nil_append, ptPapply0_cons_cons]
      simp only [List.foldl_cons, List.foldl_nil, ptPapply0, bindNT]
    | cons y ys =>
      rw [List.cons_append, ptPapply0_cons_cons]
      rw [List.cons_append] at ih
      rw [ih (bindNT0 .nPConApp [a, x])]
      simp only [List.foldl_cons]

/-- Original `cmlPEG_def` (`cmlPEGScript.sml:211`): the CakeML grammar.  HOL's
    `FEMPTY |++ [...]` is `HolFiniteMapExact.updateListEq` on the empty map,
    `«…»` literals are `ofString`, HOL's `string` errors are `List HolChar`
    literals through `ofString`/`explode`, HOL's `o` composition is a lambda,
    `FOLDL` is `List.foldl`, `MAP` is `List.map` and `IS_SOME` is
    `Option.isSome`. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "cmlPEG_def"]
noncomputable def cmlPEG :
    Peg Token Nonterminal (List (ParseTree Token Nonterminal Locs)) (List HolChar) where
  anyEof := (ofString "Didn't expect an EOF").explode
  tokFalse := (ofString "Failed to see expected token").explode
  tokEof := (ofString "Failed to see expected token; saw EOF instead").explode
  notFail := (ofString "Not combinator failed").explode
  start := pnt .nTopLevelDecs
  rules := HolFiniteMapExact.empty.updateListEq [
    (mkNT .nV, pegV),
    (mkNT .nTyvarN, pegfCml (.tok isTyvarT mktokLf) (bindNT .nTyvarN)),
    (mkNT .nFQV, choicelCml [pegfCml (pnt .nV) (bindNT .nFQV), pegLongV]),
    (mkNT .nEapp,
      seqlCml [pnt .nEbase, .rpt (pnt .nEbase) List.flatten]
        (fun l => match l with
          | [] => []
          | h :: t => [List.foldl (fun a b => mkNd (mkNT .nEapp) [a, b])
              (mkNd (mkNT .nEapp) [h]) t])),
    (mkNT .nElist1,
      seqlCml [pnt .nE, tryCml (seqlCml [tokeq .commaT, pnt .nElist1] id)]
        (bindNT .nElist1)),
    (mkNT .nMultOps,
      pegfCml (choicelCml (tokSymP (fun s => validMultSym (MlString.explode s)) ::
          List.map tokeq [.starT, .alphaT (ofString "mod"), .alphaT (ofString "div")]))
        (bindNT .nMultOps)),
    (mkNT .nAddOps, pegfCml (tokSymP (fun s => validAddSym (MlString.explode s)))
      (bindNT .nAddOps)),
    (mkNT .nRelOps,
      pegfCml (choicelCml [tokeq .equalsT,
          tokSymP (fun s => validRelSym (MlString.explode s))]) (bindNT .nRelOps)),
    (mkNT .nListOps, pegfCml (tokSymP (fun s => validListSym (MlString.explode s)))
      (bindNT .nListOps)),
    (mkNT .nCompOps,
      pegfCml (choicelCml [tokeq (.symbolT (ofString ":=")),
          tokeq (.alphaT (ofString "o"))]) (bindNT .nCompOps)),
    (mkNT .nOpID,
      choicelCml [
        .tok (fun t => (destLongidT t).bind (fun p =>
            if p.2 ≠ ofString "" then some () else none) = some ())
          (fun t => bindNT .nOpID (mktokLf t)),
        .tok (fun t => (destSymbolT t).bind (fun s =>
            if s ≠ ofString "" then some () else none) = some ())
          (fun t => bindNT .nOpID (mktokLf t)),
        .tok (fun t => (destAlphaT t).bind (fun s =>
            if s ≠ ofString "" then some () else none) = some ())
          (fun t => bindNT .nOpID (mktokLf t)),
        pegfCml (tokeq .starT) (bindNT .nOpID),
        pegfCml (tokeq .equalsT) (bindNT .nOpID)]),
    (mkNT .nEliteral,
      choicelCml [
        .tok isInt (fun t => bindNT .nEliteral (mktokLf t)),
        .tok isString (fun t => bindNT .nEliteral (mktokLf t)),
        .tok isCharT (fun t => bindNT .nEliteral (mktokLf t)),
        .tok isWordT (fun t => bindNT .nEliteral (mktokLf t)),
        .tok (fun t => (destFFIT t).isSome) (fun t => bindNT .nEliteral (mktokLf t))]),
    (mkNT .nEbase,
      choicelCml [
        pegfCml (pnt .nEliteral) (bindNT .nEbase),
        seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nEbase),
        pegEbaseParen,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nElist1), tokeq .rbrackT]
          (bindNT .nEbase),
        seqlCml [tokeq .letT, pnt .nLetDecs, tokeq .inT, pnt .nEseq, tokeq .endT]
          (bindNT .nEbase),
        pegfCml (pnt .nFQV) (bindNT .nEbase),
        pegfCml (pnt .nConstructorName) (bindNT .nEbase),
        seqlCml [tokeq .opT, pnt .nOpID] (bindNT .nEbase)]),
    (mkNT .nEseq,
      seqlCml [pnt .nE, tryCml (seqlCml [tokeq .semicolonT, pnt .nEseq] id)]
        (bindNT .nEseq)),
    (mkNT .nEmult, pegLinfix (mkNT .nEmult) (pnt .nEapp) (pnt .nMultOps)),
    (mkNT .nEadd, pegLinfix (mkNT .nEadd) (pnt .nEmult) (pnt .nAddOps)),
    (mkNT .nElistop,
      seqlCml [pnt .nEadd, tryCml (seqlCml [pnt .nListOps, pnt .nElistop] id)]
        (bindNT .nElistop)),
    (mkNT .nErel, pegLinfix (mkNT .nErel) (pnt .nElistop) (pnt .nRelOps)),
    (mkNT .nEcomp, pegLinfix (mkNT .nEcomp) (pnt .nErel) (pnt .nCompOps)),
    (mkNT .nEbefore,
      pegLinfix (mkNT .nEbefore) (pnt .nEcomp) (tokeq (.alphaT (ofString "before")))),
    (mkNT .nEtyped,
      seqlCml [pnt .nEbefore, tryCml (seqlCml [tokeq .colonT, pnt .nType] id)]
        (bindNT .nEtyped)),
    (mkNT .nElogicAND,
      pegLinfix (mkNT .nElogicAND) (pnt .nEtyped) (tokeq .andalsoT)),
    (mkNT .nElogicOR,
      pegLinfix (mkNT .nElogicOR) (pnt .nElogicAND) (tokeq .orelseT)),
    (mkNT .nEhandle,
      seqlCml [pnt .nElogicOR, tryCml (seqlCml [tokeq .handleT, pnt .nPEs] id)]
        (bindNT .nEhandle)),
    (mkNT .nE,
      choicelCml [
        seqlCml [tokeq .raiseT, pnt .nE] (bindNT .nE),
        pegfCml (pnt .nEhandle) (bindNT .nE),
        seqlCml [tokeq .ifT, pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nE]
          (bindNT .nE),
        seqlCml [tokeq .fnT, pnt .nPattern, tokeq .darrowT, pnt .nE] (bindNT .nE),
        seqlCml [tokeq .caseT, pnt .nE, tokeq .ofT, pnt .nPEs] (bindNT .nE)]),
    (mkNT .nPEs, seqlCml [pnt .nPattern, tokeq .darrowT, pnt .nPE] (bindNT .nPEs)),
    (mkNT .nPE,
      choicelCml [
        seqlCml [tokeq .ifT, pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nPE]
          (bindNT .nPE),
        seqlCml [tokeq .caseT, pnt .nE, tokeq .ofT, pnt .nPEs] (bindNT .nPE),
        seqlCml [tokeq .fnT, pnt .nPattern, tokeq .darrowT, pnt .nE] (bindNT .nPE),
        seqlCml [tokeq .raiseT, pnt .nPE] (bindNT .nPE),
        seqlCml [pnt .nElogicOR, pnt .nPEsfx] (bindNT .nPE)]),
    (mkNT .nPEsfx,
      choicelCml [
        seqlCml [tokeq .handleT, pnt .nPEs] (bindNT .nPEsfx),
        seqlCml [tokeq .barT, pnt .nPEs] (bindNT .nPEsfx),
        pegfCml (.empty []) (bindNT .nPEsfx)]),
    (mkNT .nAndFDecls,
      pegLinfix (mkNT .nAndFDecls) (pnt .nFDecl) (tokeq .andT)),
    (mkNT .nFDecl,
      seqlCml [pnt .nV, pnt .nPbaseList1, tokeq .equalsT, pnt .nE]
        (bindNT .nFDecl)),
    (mkNT .nPbaseList1,
      seqlCml [pnt .nPbase, tryCml (pnt .nPbaseList1)] (bindNT .nPbaseList1)),
    (mkNT .nType,
      seqlCml [pnt .nPType, tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)]
        (bindNT .nType)),
    (mkNT .nDType,
      seqlCml [pnt .nTbase, .rpt (pnt .nTyOp) List.flatten]
        (fun subs => match subs with
          | [] => []
          | h :: t => [List.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
              (mkNd (mkNT .nDType) [h]) t])),
    (mkNT .nTbase,
      choicelCml [
        seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nTbase),
        seqlCml [tokeq .lparT, pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
          (bindNT .nTbase),
        .tok isTyvarT (fun t => bindNT .nTbase (mktokLf t)),
        pegfCml (pnt .nTyOp) (bindNT .nTbase)]),
    (mkNT .nPTbase,
      choicelCml [
        seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nPTbase),
        .tok isTyvarT (fun t => bindNT .nPTbase (mktokLf t)),
        pegfCml (pnt .nTyOp) (bindNT .nPTbase)]),
    (mkNT .nTypeList2,
      seqlCml [pnt .nType, tokeq .commaT, pnt .nTypeList1] (bindNT .nTypeList2)),
    (mkNT .nTypeList1,
      seqlCml [pnt .nType, tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)]
        (bindNT .nTypeList1)),
    (mkNT .nTbaseList,
      pegfCml (tryCml (seqlCml [pnt .nPTbase, pnt .nTbaseList] id))
        (bindNT .nTbaseList)),
    (mkNT .nTyOp,
      pegfCml (choicelCml [pnt .nUQTyOp, .tok isLongidT mktokLf]) (bindNT .nTyOp)),
    (mkNT .nUQTyOp, pegfCml (.tok isAlphaSym mktokLf) (bindNT .nUQTyOp)),
    (mkNT .nPType,
      seqlCml [pnt .nDType, tryCml (seqlCml [tokeq .starT, pnt .nPType] id)]
        (bindNT .nPType)),
    (mkNT .nTypeName,
      choicelCml [
        pegfCml (pnt .nUQTyOp) (bindNT .nTypeName),
        seqlCml [tokeq .lparT, pnt .nTyVarList, tokeq .rparT, pnt .nUQTyOp]
          (bindNT .nTypeName),
        seqlCml [.tok isTyvarT mktokLf, pnt .nUQTyOp] (bindNT .nTypeName)]),
    (mkNT .nTyVarList,
      pegLinfix (mkNT .nTyVarList) (pnt .nTyvarN) (tokeq .commaT)),
    (mkNT .nTypeDec, pegTypeDec),
    (mkNT .nDtypeDecl,
      seqlCml [pnt .nTypeName, tokeq .equalsT,
          pegLinfix (mkNT .nDtypeCons) (pnt .nDconstructor) (tokeq .barT)]
        (bindNT .nDtypeDecl)),
    (mkNT .nDconstructor,
      seqlCml [pnt .nUQConstructorName, pnt .nTbaseList] (bindNT .nDconstructor)),
    (mkNT .nUQConstructorName, pegUQConstructorName),
    (mkNT .nConstructorName,
      choicelCml [
        pegfCml (pnt .nUQConstructorName) (bindNT .nConstructorName),
        .tok (fun t => (destLongidT t).bind (fun p =>
            if p.2 ≠ ofString "" ∧ isAlphaChar (strsub p.2 0) ∧
              isUpperChar (strsub p.2 0) then some () else none) = some ())
          (fun t => bindNT .nConstructorName (mktokLf t))]),
    (mkNT .nPbase,
      pegfCml
        (choicelCml [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
            .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
            tokeq .underbarT,
            seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList), tokeq .rbrackT] id,
            seqlCml [tokeq .opT, pnt .nOpID] id])
        (bindNT .nPbase)),
    (mkNT .nPapp,
      choicelCml [
        seqlCml [pnt .nConstructorName, .rpt (pnt .nPbase) List.flatten]
          (fun pts => if pts.length = 1 then bindNT .nPapp (bindNT .nPbase pts)
            else match pts with
              | [] => []
              | [_] => []
              | _ => ptPapply pts),
        pegfCml (pnt .nPbase) (bindNT .nPapp)]),
    (mkNT .nPcons,
      seqlCml [pnt .nPapp,
          tryCml (seqlCml [tokeq (.symbolT (ofString "::")), pnt .nPcons] id)]
        (bindNT .nPcons)),
    (mkNT .nPas,
      seqlCml [tryCml (seqlCml [pnt .nV, tokeq .asT] id), pnt .nPcons]
        (bindNT .nPas)),
    (mkNT .nPattern,
      seqlCml [pnt .nPas, tryCml (seqlCml [tokeq .colonT, pnt .nType] id)]
        (bindNT .nPattern)),
    (mkNT .nPatternList,
      seqlCml [pnt .nPattern,
          tryCml (seqlCml [tokeq .commaT, pnt .nPatternList] id)]
        (bindNT .nPatternList)),
    (mkNT .nPtuple,
      choicelCml [
        seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nPtuple),
        seqlCml [tokeq .lparT, pnt .nPatternList, tokeq .rparT] (bindNT .nPtuple)]),
    (mkNT .nLetDec,
      choicelCml [
        seqlCml [tokeq .valT, pnt .nPattern, tokeq .equalsT, pnt .nE]
          (bindNT .nLetDec),
        seqlCml [tokeq .funT, pnt .nAndFDecls] (bindNT .nLetDec)]),
    (mkNT .nLetDecs,
      choicelCml [
        seqlCml [pnt .nLetDec, pnt .nLetDecs] (bindNT .nLetDecs),
        seqlCml [tokeq .semicolonT, pnt .nLetDecs] (bindNT .nLetDecs),
        pegfCml (.empty []) (bindNT .nLetDecs)]),
    (mkNT .nDecl,
      choicelCml [
        seqlCml [tokeq .valT, pnt .nPattern, tokeq .equalsT, pnt .nE] (bindNT .nDecl),
        seqlCml [tokeq .funT, pnt .nAndFDecls] (bindNT .nDecl),
        seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nDecl),
        seqlCml [tokeq .localT, pnt .nDecls, tokeq .inT, pnt .nDecls, tokeq .endT]
          (bindNT .nDecl),
        seqlCml [pnt .nTypeDec] (bindNT .nDecl),
        seqlCml [pnt .nTypeAbbrevDec] (bindNT .nDecl),
        seqlCml [pnt .nStructure] (bindNT .nDecl)]),
    (mkNT .nTypeAbbrevDec,
      seqlCml [tokeq .typeT, pnt .nTypeName, tokeq .equalsT, pnt .nType]
        (bindNT .nTypeAbbrevDec)),
    (mkNT .nDecls,
      choicelCml [
        seqlCml [pnt .nDecl, pnt .nDecls] (bindNT .nDecls),
        seqlCml [tokeq .semicolonT, pnt .nDecls] (bindNT .nDecls),
        pegfCml (.empty []) (bindNT .nDecls)]),
    (mkNT .nOptTypEqn,
      choicelCml [
        seqlCml [tokeq .equalsT, pnt .nType] (bindNT .nOptTypEqn),
        pegfCml (.empty []) (bindNT .nOptTypEqn)]),
    (mkNT .nSpecLine,
      choicelCml [
        seqlCml [tokeq .valT, pnt .nV, tokeq .colonT, pnt .nType] (bindNT .nSpecLine),
        seqlCml [tokeq .typeT, pnt .nTypeName, pnt .nOptTypEqn] (bindNT .nSpecLine),
        seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nSpecLine),
        pegfCml (pnt .nTypeDec) (bindNT .nSpecLine)]),
    (mkNT .nSpecLineList,
      choicelCml [
        seqlCml [pnt .nSpecLine, pnt .nSpecLineList] (bindNT .nSpecLineList),
        seqlCml [tokeq .semicolonT, pnt .nSpecLineList] (bindNT .nSpecLineList),
        pegfCml (.empty []) (bindNT .nSpecLineList)]),
    (mkNT .nSignatureValue,
      seqlCml [tokeq .sigT, pnt .nSpecLineList, tokeq .endT]
        (bindNT .nSignatureValue)),
    (mkNT .nOptionalSignatureAscription,
      pegfCml (tryCml (seqlCml [tokeq .sealT, pnt .nSignatureValue] id))
        (bindNT .nOptionalSignatureAscription)),
    (mkNT .nStructName, pegStructName),
    (mkNT .nStructure,
      seqlCml [tokeq .structureT, pnt .nStructName, pnt .nOptionalSignatureAscription,
          tokeq .equalsT, tokeq .structT, pnt .nDecls, tokeq .endT]
        (bindNT .nStructure)),
    (mkNT .nTopLevelDecs,
      choicelCml [
        seqlCml [pnt .nE, tokeq .semicolonT, pnt .nTopLevelDecs]
          (bindNT .nTopLevelDecs),
        seqlCml [pnt .nDecl, pnt .nNonETopLevelDecs] (bindNT .nTopLevelDecs),
        seqlCml [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nTopLevelDecs),
        pegfCml (.empty []) (bindNT .nTopLevelDecs)]),
    (mkNT .nNonETopLevelDecs,
      choicelCml [
        seqlCml [pnt .nDecl, pnt .nNonETopLevelDecs] (bindNT .nNonETopLevelDecs),
        seqlCml [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nNonETopLevelDecs),
        pegfCml (.empty []) (bindNT .nNonETopLevelDecs)])]

/-- Internal helper: `Peg0` of a sequence needs both parts zero-width. -/
theorem peg0_seq {α β γ ε : Type} (G : Peg α β γ ε) (e1 e2 : PegSym α β γ ε)
    (f : γ → γ → γ) :
    Peg0 G (.seq e1 e2 f) ↔ Peg0 G e1 ∧ Peg0 G e2 := by
  constructor
  · intro h
    cases h with
    | seq _ _ _ h1 h2 => exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact .seq e1 e2 f h1 h2

/-- Internal helper: `Peg0` of a choice. -/
theorem peg0_choice {α β γ ε : Type} (G : Peg α β γ ε) (e1 e2 : PegSym α β γ ε)
    (f : Sum γ γ → γ) :
    Peg0 G (.choice e1 e2 f) ↔ Peg0 G e1 ∨ PegFail G e1 ∧ Peg0 G e2 := by
  constructor
  · intro h
    cases h with
    | choice1 _ _ _ h1 => exact Or.inl h1
    | choice2 _ _ _ h1 h2 => exact Or.inr ⟨h1, h2⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact .choice1 e1 e2 f h1
    · exact .choice2 e1 e2 f h1 h2

/-- Internal helper: `Peg0` of a negation. -/
theorem peg0_not {α β γ ε : Type} (G : Peg α β γ ε) (e : PegSym α β γ ε) (c : γ) :
    Peg0 G (.not e c) ↔ PegFail G e := by
  constructor
  · intro h
    cases h with
    | not _ _ h => exact h
  · intro h
    exact .not e c h

/-- Internal helper: `empty` is zero-width. -/
theorem peg0_empty {α β γ ε : Type} (G : Peg α β γ ε) (c : γ) : Peg0 G (.empty c) :=
  .empty c

/-- Internal helper: `empty` never fails. -/
theorem pegFail_empty {α β γ ε : Type} (G : Peg α β γ ε) (c : γ) :
    ¬ PegFail G (.empty c) := by
  intro h
  cases h

/-- Original `peg0_pegf` (`cmlPEGScript.sml:643`). -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg0_pegf"]
theorem peg0_pegf {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (s : PegSym α β (List δ) ε) (f : List δ → List δ) :
    Peg0 G (pegfCml s f) ↔ Peg0 G s := by
  simp only [pegfCml]
  rw [peg0_seq]
  exact ⟨fun h => h.1, fun h => ⟨h, peg0_empty G []⟩⟩

/-- Original `peg0_seql` (`cmlPEGScript.sml:648`). -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg0_seql"]
theorem peg0_seql {α β δ ε : Type} (G : Peg α β (List δ) ε) (f : List δ → List δ)
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε)) :
    (Peg0 G (seqlCml [] f) ↔ True) ∧
      (Peg0 G (seqlCml (h :: t) f) ↔ Peg0 G h ∧ Peg0 G (seqlCml t id)) := by
  constructor
  · simp only [seqlCml, List.foldr_nil, peg0_pegf]
    exact ⟨fun _ => trivial, fun _ => peg0_empty G []⟩
  · simp only [seqlCml, List.foldr_cons, peg0_pegf, peg0_seq]

/-- Original `peg0_tokeq` (`cmlPEGScript.sml:656`). -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg0_tokeq"]
theorem peg0_tokeq {β ε : Type} (G : Peg Token β (List (ParseTree Token β Locs)) ε)
    (t : Token) : Peg0 G (tokeq t) ↔ False := by
  constructor
  · intro h
    simp only [tokeq] at h
    cases h
  · intro h
    exact h.elim

/-- Original `peg0_tokSymP` (`cmlPEGScript.sml:661`). -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg0_tokSymP"]
theorem peg0_tokSymP {β ε : Type} (G : Peg Token β (List (ParseTree Token β Locs)) ε)
    (P : Flapjack.Basis.Pure.MlString.MlString → Bool) : Peg0 G (tokSymP P) ↔ False := by
  constructor
  · intro h
    simp only [tokSymP] at h
    cases h
  · intro h
    exact h.elim

/-- Original `peg0_choicel` (`cmlPEGScript.sml:666`). -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg0_choicel"]
theorem peg0_choicel {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε)) :
    (Peg0 G (choicelCml []) ↔ False) ∧
      (Peg0 G (choicelCml (h :: t)) ↔
        Peg0 G h ∨ PegFail G h ∧ Peg0 G (choicelCml t)) := by
  constructor
  · simp only [choicelCml, peg0_not]
    exact ⟨fun h => absurd h (pegFail_empty G []), fun h => h.elim⟩
  · simp only [choicelCml, peg0_choice]

/-- Original `subexprs_pnt` (`cmlPEGScript.sml:768`, local): the sub-expressions
    of a nonterminal reference are just itself. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "subexprs_pnt"]
theorem subexprs_pnt {α β ε : Type} (n : Nonterminal) :
    subexprs (pnt (α := α) (β := β) (ε := ε) n) =
      {pnt (α := α) (β := β) (ε := ε) n} := by
  simp only [pnt, subexprs]

/-- Original `frange_image` (`cmlPEGScript.sml:588`, local): the range of a
    finite map is the image of its domain under FAPPLY. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "frange_image"
  (fmap_as_finite_support_parameters := [f])
  (total_function_inhabitants := [β])]
theorem frange_image {α β : Type} [Nonempty β] (f : HolFiniteMapExact α β) :
    holFrange f = Set.image (holFapply f) f.domain := rfl

/-- Canonical-map codec witness for `frange_image`'s map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_frange_image_f {α β : Type}
    (f : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport =
        f.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000

/-- Original `FDOM_cmlPEG` (`cmlPEGScript.sml:566`): the grammar's rule keys,
    computed from the `FEMPTY |++ [...]` table.  HOL's `FDOM` is the reviewed
    `HolFiniteMapExact.dom`; the literal lists the keys in the table's insertion
    order (HOL's `SIMP_CONV` emits the reverse order; the set is the same). -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "FDOM_cmlPEG"]
theorem FDOM_cmlPEG :
    cmlPEG.rules.dom =
      {mkNT .nV, mkNT .nTyvarN, mkNT .nFQV, mkNT .nEapp, mkNT .nElist1,
        mkNT .nMultOps, mkNT .nAddOps, mkNT .nRelOps, mkNT .nListOps,
        mkNT .nCompOps, mkNT .nOpID, mkNT .nEliteral, mkNT .nEbase, mkNT .nEseq,
        mkNT .nEmult, mkNT .nEadd, mkNT .nElistop, mkNT .nErel, mkNT .nEcomp,
        mkNT .nEbefore, mkNT .nEtyped, mkNT .nElogicAND, mkNT .nElogicOR,
        mkNT .nEhandle, mkNT .nE, mkNT .nPEs, mkNT .nPE, mkNT .nPEsfx,
        mkNT .nAndFDecls, mkNT .nFDecl, mkNT .nPbaseList1, mkNT .nType,
        mkNT .nDType, mkNT .nTbase, mkNT .nPTbase, mkNT .nTypeList2,
        mkNT .nTypeList1, mkNT .nTbaseList, mkNT .nTyOp, mkNT .nUQTyOp,
        mkNT .nPType, mkNT .nTypeName, mkNT .nTyVarList, mkNT .nTypeDec,
        mkNT .nDtypeDecl, mkNT .nDconstructor, mkNT .nUQConstructorName,
        mkNT .nConstructorName, mkNT .nPbase, mkNT .nPapp, mkNT .nPcons,
        mkNT .nPas, mkNT .nPattern, mkNT .nPatternList, mkNT .nPtuple,
        mkNT .nLetDec, mkNT .nLetDecs, mkNT .nDecl, mkNT .nTypeAbbrevDec,
        mkNT .nDecls, mkNT .nOptTypEqn, mkNT .nSpecLine, mkNT .nSpecLineList,
        mkNT .nSignatureValue, mkNT .nOptionalSignatureAscription,
        mkNT .nStructName, mkNT .nStructure, mkNT .nTopLevelDecs,
        mkNT .nNonETopLevelDecs} := by
  simp only [cmlPEG, dom_updateListEq]
  ext key
  simp only [HolFiniteMapExact.dom, HolFiniteMapExact.empty, List.map_cons, List.map_nil,
    Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, ne_eq, List.mem_cons,
    List.not_mem_nil, not_true, false_or]
  simp

/-- Original `FDOM_cmlPEG_nts` (`cmlPEGScript.sml:821`): every rule key of the
    grammar is in `FDOM cmlPEG`, one conjunct per key in the table's order. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "FDOM_cmlPEG_nts"]
theorem FDOM_cmlPEG_nts :
    mkNT .nV ∈ cmlPEG.rules.dom ∧ mkNT .nTyvarN ∈ cmlPEG.rules.dom ∧
      mkNT .nFQV ∈ cmlPEG.rules.dom ∧ mkNT .nEapp ∈ cmlPEG.rules.dom ∧
      mkNT .nElist1 ∈ cmlPEG.rules.dom ∧ mkNT .nMultOps ∈ cmlPEG.rules.dom ∧
      mkNT .nAddOps ∈ cmlPEG.rules.dom ∧ mkNT .nRelOps ∈ cmlPEG.rules.dom ∧
      mkNT .nListOps ∈ cmlPEG.rules.dom ∧ mkNT .nCompOps ∈ cmlPEG.rules.dom ∧
      mkNT .nOpID ∈ cmlPEG.rules.dom ∧ mkNT .nEliteral ∈ cmlPEG.rules.dom ∧
      mkNT .nEbase ∈ cmlPEG.rules.dom ∧ mkNT .nEseq ∈ cmlPEG.rules.dom ∧
      mkNT .nEmult ∈ cmlPEG.rules.dom ∧ mkNT .nEadd ∈ cmlPEG.rules.dom ∧
      mkNT .nElistop ∈ cmlPEG.rules.dom ∧ mkNT .nErel ∈ cmlPEG.rules.dom ∧
      mkNT .nEcomp ∈ cmlPEG.rules.dom ∧ mkNT .nEbefore ∈ cmlPEG.rules.dom ∧
      mkNT .nEtyped ∈ cmlPEG.rules.dom ∧ mkNT .nElogicAND ∈ cmlPEG.rules.dom ∧
      mkNT .nElogicOR ∈ cmlPEG.rules.dom ∧ mkNT .nEhandle ∈ cmlPEG.rules.dom ∧
      mkNT .nE ∈ cmlPEG.rules.dom ∧ mkNT .nPEs ∈ cmlPEG.rules.dom ∧
      mkNT .nPE ∈ cmlPEG.rules.dom ∧ mkNT .nPEsfx ∈ cmlPEG.rules.dom ∧
      mkNT .nAndFDecls ∈ cmlPEG.rules.dom ∧ mkNT .nFDecl ∈ cmlPEG.rules.dom ∧
      mkNT .nPbaseList1 ∈ cmlPEG.rules.dom ∧ mkNT .nType ∈ cmlPEG.rules.dom ∧
      mkNT .nDType ∈ cmlPEG.rules.dom ∧ mkNT .nTbase ∈ cmlPEG.rules.dom ∧
      mkNT .nPTbase ∈ cmlPEG.rules.dom ∧ mkNT .nTypeList2 ∈ cmlPEG.rules.dom ∧
      mkNT .nTypeList1 ∈ cmlPEG.rules.dom ∧ mkNT .nTbaseList ∈ cmlPEG.rules.dom ∧
      mkNT .nTyOp ∈ cmlPEG.rules.dom ∧ mkNT .nUQTyOp ∈ cmlPEG.rules.dom ∧
      mkNT .nPType ∈ cmlPEG.rules.dom ∧ mkNT .nTypeName ∈ cmlPEG.rules.dom ∧
      mkNT .nTyVarList ∈ cmlPEG.rules.dom ∧ mkNT .nTypeDec ∈ cmlPEG.rules.dom ∧
      mkNT .nDtypeDecl ∈ cmlPEG.rules.dom ∧ mkNT .nDconstructor ∈ cmlPEG.rules.dom ∧
      mkNT .nUQConstructorName ∈ cmlPEG.rules.dom ∧
      mkNT .nConstructorName ∈ cmlPEG.rules.dom ∧
      mkNT .nPbase ∈ cmlPEG.rules.dom ∧ mkNT .nPapp ∈ cmlPEG.rules.dom ∧
      mkNT .nPcons ∈ cmlPEG.rules.dom ∧ mkNT .nPas ∈ cmlPEG.rules.dom ∧
      mkNT .nPattern ∈ cmlPEG.rules.dom ∧ mkNT .nPatternList ∈ cmlPEG.rules.dom ∧
      mkNT .nPtuple ∈ cmlPEG.rules.dom ∧ mkNT .nLetDec ∈ cmlPEG.rules.dom ∧
      mkNT .nLetDecs ∈ cmlPEG.rules.dom ∧ mkNT .nDecl ∈ cmlPEG.rules.dom ∧
      mkNT .nTypeAbbrevDec ∈ cmlPEG.rules.dom ∧ mkNT .nDecls ∈ cmlPEG.rules.dom ∧
      mkNT .nOptTypEqn ∈ cmlPEG.rules.dom ∧ mkNT .nSpecLine ∈ cmlPEG.rules.dom ∧
      mkNT .nSpecLineList ∈ cmlPEG.rules.dom ∧
      mkNT .nSignatureValue ∈ cmlPEG.rules.dom ∧
      mkNT .nOptionalSignatureAscription ∈ cmlPEG.rules.dom ∧
      mkNT .nStructName ∈ cmlPEG.rules.dom ∧ mkNT .nStructure ∈ cmlPEG.rules.dom ∧
      mkNT .nTopLevelDecs ∈ cmlPEG.rules.dom ∧
      mkNT .nNonETopLevelDecs ∈ cmlPEG.rules.dom := by
  simp [FDOM_cmlPEG]

end Flapjack.CakeParser
