module

public import Flapjack.Pancake.Parser.PanLexer

-- Checks below run compiled code from these modules.
public meta import Flapjack.Pancake.Parser.PanLexer
public meta import Flapjack.Basis.Pure.MlString
public meta import Flapjack.Misc.Location
@[expose] public section

/-! Direct HOL oracle parity for the faithful PanLexer port. The expected values
reproduce `scripts/hol-probes/pan_lexer_hol_parity_probe.out`, produced by EVAL
on the original `panLexerScript.sml` entrypoints `pancake_lex` and
`safe_pancake_lex`. -/
namespace Flapjack.Test.PanLexerHOLParity

open Flapjack.Basis.Pure.MlString Flapjack.Misc.Location
open Flapjack.Pancake.Parser

private def chars (s : String) : List HolChar := (ofString s).explode

private def loc (r1 c1 r2 c2 : Nat) : Locs := .locs (.posn r1 c1) (.posn r2 c2)

private def simpleTokens : List (Token × Locs) :=
  [(.identT (chars "x"), loc 1 1 1 2),
   (.plusT, loc 1 3 1 3),
   (.intT 1, loc 1 4 1 5)]

private def lineCommentTokens : List (Token × Locs) :=
  [(.intT 1, loc 1 1 1 2),
   (.intT 3, loc 2 0 2 1)]

private def blockCommentTokens : List (Token × Locs) :=
  [(.intT 1, loc 1 1 1 2),
   (.intT 3, loc 1 13 1 14)]

private def annotTokens : List (Token × Locs) :=
  [(.annotCommentT (chars " note "), loc 1 1 1 12)]

private def negativeTokens : List (Token × Locs) :=
  [(.identT (chars "x"), loc 1 1 1 2),
   (.intT (-1), loc 1 2 1 3)]

private def opTokens : List (Token × Locs) :=
  [(.asrT, loc 1 1 1 2),
   (.lsrT, loc 1 3 1 5),
   (.rorT, loc 1 6 1 8),
   (.higheqT, loc 1 9 1 11)]

private def keywordTokens : List (Token × Locs) :=
  [(.keywordT .baseK, loc 1 1 1 6),
   (.keywordT .biwK, loc 1 7 1 11),
   (.keywordT .baseK, loc 1 12 1 16),
   (.foreignIdent (chars "write"), loc 1 17 1 23)]

private def lexChecks : Bool :=
  pancakeLex (chars "x + 1") == simpleTokens &&
    pancakeLex (chars "1 // two\n3") == lineCommentTokens &&
    pancakeLex (chars "1 /* two */ 3") == blockCommentTokens &&
    pancakeLex (chars "/@ note @/") == annotTokens &&
    pancakeLex (chars "x-1") == negativeTokens &&
    pancakeLex (chars ">> >>> #>> >=+") == opTokens &&
    pancakeLex (chars "@base @biw @top @write") == keywordTokens

private def safeOkCheck : Bool :=
  match safePancakeLex (chars "1 + 2") with
  | .inl tokens =>
      tokens == [(.intT 1, loc 1 1 1 2), (.plusT, loc 1 3 1 3),
        (.intT 2, loc 1 4 1 5)]
  | .inr _ => false

private def safeErrCheck : Bool :=
  match safePancakeLex (chars "/*") with
  | .inl _ => false
  | .inr errors =>
      errors == [(ofString "Malformed comment", loc 1 1 1 3)]

private def parityCheck : Bool := lexChecks && safeOkCheck && safeErrCheck

#guard parityCheck

end Flapjack.Test.PanLexerHOLParity
