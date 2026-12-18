(* Typed captures for astScript.sml `Seqs_def` and `Funs_def`: the right-nested
   Let chain and the nested Fun abstractions. *)
load "preamble";
load "astTheory";
open HolKernel Parse boolLib bossLib preamble astTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "ast", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in ast>\n");

val _ = emit "Seqs_def_typed" "Seqs_def";
val _ = emit "Funs_def_typed" "Funs_def";
