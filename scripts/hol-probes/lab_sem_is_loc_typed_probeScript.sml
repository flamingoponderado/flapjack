(* Typed capture for labSemScript.sml `is_Loc_def`: the word_loc classifier. *)
load "preamble";
load "labSemTheory";
open HolKernel Parse boolLib bossLib preamble labSemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "labSem", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in labSem>\n");

val _ = emit "is_Loc_def_typed" "is_Loc_def";
