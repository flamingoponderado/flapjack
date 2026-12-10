module

public import Flapjack.CakeParser.PegCml
public import Flapjack.CakeParser.Grammar
public import Flapjack.Basis.Pure.MlString.Ops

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

end Flapjack.CakeParser
