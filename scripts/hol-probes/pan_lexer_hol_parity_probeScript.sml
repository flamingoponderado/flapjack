(* Direct HOL EVAL observations of the original panLexer language entrypoints
   used by the faithful Lean PanLexer parity test. *)
load "bossLib";
load "preamble";
load "panLexerTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open panLexerTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun print_eval label q =
  let val th = EVAL q in
    print (label ^ "=");
    print_term (rconc th);
    print "\n"
  end;

val _ = print_eval "hol_lex_simple" ``pancake_lex "x + 1"``;
val _ = print_eval "hol_lex_line_comment" ``pancake_lex "1 // two\n3"``;
val _ = print_eval "hol_lex_block_comment" ``pancake_lex "1 /* two */ 3"``;
val _ = print_eval "hol_lex_annot" ``pancake_lex "/@ note @/"``;
val _ = print_eval "hol_lex_negative" ``pancake_lex "x-1"``;
val _ = print_eval "hol_lex_ops" ``pancake_lex ">> >>> #>> >=+"``;
val _ = print_eval "hol_lex_keywords" ``pancake_lex "@base @biw @top @write"``;
val _ = print_eval "hol_safe_ok" ``safe_pancake_lex "1 + 2"``;
val _ = print_eval "hol_safe_err" ``safe_pancake_lex "/*"``;
