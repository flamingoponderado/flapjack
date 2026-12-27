(* Typed captures for the `cmlParseScript.sml` token-to-AST parser
   definitions ported in `Flapjack/CakeParser/CmlParse.lean`. *)
load "cmlParseTheory";
open HolKernel Parse boolLib bossLib;

open cmlParseTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "destResult_def_typed_cml" cmlParseTheory.destResult_def;
val _ = emit "pegresult_bind_def_typed" cmlParseTheory.pegresult_bind_def;
val _ = emit "pegresult_choice_def_typed" cmlParseTheory.pegresult_choice_def;
val _ = emit "toks_to_loc_def_typed" cmlParseTheory.toks_to_loc_def;
val _ = emit "pegresult_guard_def_typed" cmlParseTheory.pegresult_guard_def;
val _ = emit "optlift_def_typed" cmlParseTheory.optlift_def;
val _ = emit "cmlParseExpr_def_typed" cmlParseTheory.cmlParseExpr_def;
val _ = emit "parse_prog_def_typed" cmlParseTheory.parse_prog_def;
