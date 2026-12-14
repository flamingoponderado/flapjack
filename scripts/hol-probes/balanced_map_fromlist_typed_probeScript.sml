(* Typed capture for balanced_map fromList_def
   (HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml). *)
load "bossLib";
load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "balanced_map", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in balanced_map>\n");

val _ = emit "bm_fromList_def_typed" "fromList_def";
