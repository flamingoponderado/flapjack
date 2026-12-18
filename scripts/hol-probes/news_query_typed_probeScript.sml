(* Typed capture for newsScript.sml `query_news_def`: the definition's body
   contains the build-time `feature_lines_tm` list of enabled feature names
   lifted from NEWS.md, so printing the definition pins that literal exactly. *)
load "preamble";
load "newsTheory";
open HolKernel Parse boolLib bossLib preamble newsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "news", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in news>\n");

val _ = emit "query_news_def_typed" "query_news_def";
