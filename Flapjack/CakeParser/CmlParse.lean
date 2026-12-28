module

public import Flapjack.CakeParser.PegExec
public import Flapjack.CakeParser.PegCmlGrammar
public import Flapjack.CakeParser.PtreeConversion.Decls
public import Flapjack.Misc.List

@[expose] public section

/-! `cakeml/compiler/parsing/cmlParseScript.sml`: the token-to-AST parser
definitions built on `cmlPEG` and the parse-tree conversion. -/
namespace Flapjack.CakeParser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Misc.Grammar
open Flapjack.CakeParser.PtreeConversion.Exact

/-- Flapjack helper for HOL's `cmlpegexec` overload: run `cmlPEG` from one
nonterminal with empty machine stacks and default continuations. -/
noncomputable def cmlPegExec (n : Nonterminal) (toks : List (Token × Locs)) :
    HolEvalCase Token Nonterminal
      (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)) (List HolChar) :=
  pegExec cmlPEG (pnt n) toks [] none [] .done .failed

/-- Original `destResult_def` (`cmlParseScript.sml:15`): project a finished
`cmlPEG` machine result, requiring the whole input to be consumed. -/
@[hol "cakeml/compiler/parsing/cmlParseScript.sml" "destResult_def"]
def cmlDestResult {α β γ δ : Type} :
    HolEvalCase α β γ (List HolChar) → PegResult (List δ) γ (List HolChar)
  | .result (.success [] x eo) => .success [] x eo
  | .result (.success (h :: _) _ _) =>
      .failure h.2 (ofString "Expected to be at EOF").explode
  | .result (.failure fl fe) => .failure fl fe
  | _ => .failure unknownLoc (ofString "Something catastrophic happened").explode

/-- Original `pegresult_bind_def` (`cmlParseScript.sml:24`): monadic bind for
token-stream PEG-result parsers. -/
@[hol "cakeml/compiler/parsing/cmlParseScript.sml" "pegresult_bind_def"]
def pegresultBind {α β : Type}
    (f : List (Token × Locs) →
      PegResult (List (Token × Locs)) α (List HolChar))
    (g : α → List (Token × Locs) →
      PegResult (List (Token × Locs)) β (List HolChar)) :
    List (Token × Locs) →
      PegResult (List (Token × Locs)) β (List HolChar) :=
  fun toks =>
    match f toks with
    | .success toks' x _ => g x toks'
    | .failure fl fe => .failure fl fe

/-- Original `pegresult_choice_def` (`cmlParseScript.sml:32`): try the first
parser and fall back to the second only on failure. -/
@[hol "cakeml/compiler/parsing/cmlParseScript.sml" "pegresult_choice_def"]
def pegresultChoice {α : Type}
    (f g : List (Token × Locs) →
      PegResult (List (Token × Locs)) α (List HolChar)) :
    List (Token × Locs) →
      PegResult (List (Token × Locs)) α (List HolChar) :=
  fun toks =>
    match f toks with
    | .success toks' x eo => .success toks' x eo
    | .failure _ _ => g toks

/-- Original `toks_to_loc_def` (`cmlParseScript.sml:40`): the location of the
first remaining token, or `unknown_loc` when the stream is empty. -/
@[hol "cakeml/compiler/parsing/cmlParseScript.sml" "toks_to_loc_def"]
def toksToLoc {α : Type} : List (α × Locs) → Locs
  | [] => unknownLoc
  | (_, l) :: _ => l

/-- Original `pegresult_guard_def` (`cmlParseScript.sml:45`): the monadic
`assert` parser; failure reports the first remaining token's location. -/
@[hol "cakeml/compiler/parsing/cmlParseScript.sml" "pegresult_guard_def"]
def pegresultGuard (b : Bool) :
    List (Token × Locs) →
      PegResult (List (Token × Locs)) Unit (List HolChar) :=
  fun toks =>
    if b then .success toks () none
    else .failure (toksToLoc toks) (ofString "Assert failure").explode

/-- Original `optlift_def` (`cmlParseScript.sml:61`): lift an optional value
into the parser monad, failing at the current token location on `none`. -/
@[hol "cakeml/compiler/parsing/cmlParseScript.sml" "optlift_def"]
def optlift {α : Type} :
    Option α → List (Token × Locs) →
      PegResult (List (Token × Locs)) α (List HolChar)
  | none => fun toks =>
      .failure (toksToLoc toks) (ofString "Option = NONE").explode
  | some a => fun toks => .success toks a none

/-- Original `cmlParseExpr_def` (`cmlParseScript.sml:67`): parse one
expression from the token stream. -/
@[hol "cakeml/compiler/parsing/cmlParseScript.sml" "cmlParseExpr_def"]
noncomputable def cmlParseExpr :
    List (Token × Locs) →
      PegResult (List (Token × Locs)) Flapjack.AstHOL.Exp (List HolChar) :=
  pegresultBind
    (fun toks => cmlDestResult (cmlPegExec .nE toks))
    (fun pts =>
      pegresultBind (optlift (Flapjack.oHD pts))
        (fun pt =>
          pegresultBind (optlift (ptreeExprHOL .nE pt))
            (fun ast inp => .success inp ast none)))

/-- Original `parse_prog_def` (`cmlParseScript.sml:75`): parse the top-level
declaration list of a CakeML program. -/
@[hol "cakeml/compiler/parsing/cmlParseScript.sml" "parse_prog_def"]
noncomputable def parseProg :
    List (Token × Locs) →
      PegResult (List (Token × Locs)) (List Flapjack.AstHOL.Dec) (List HolChar) :=
  pegresultBind
    (fun toks => cmlDestResult (cmlPegExec .nTopLevelDecs toks))
    (fun pts =>
      pegresultBind (optlift (Flapjack.oHD pts))
        (fun pt => optlift (ptreeTopLevelDecsHOL pt)))

end Flapjack.CakeParser
