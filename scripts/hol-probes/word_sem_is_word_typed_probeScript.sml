(* Typed capture for wordSemScript.sml `isWord_exists`: the word_loc classifier
   holds exactly on the Word constructor. *)
load "preamble";
load "wordSemTheory";
open HolKernel Parse boolLib bossLib preamble wordSemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "wordSem", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in wordSem>\n");

val _ = emit "isWord_exists_typed" "isWord_exists";
