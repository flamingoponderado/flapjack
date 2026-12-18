(* Typed captures for the balanced-map compare/submap definitions:
   splitLookup_def, compare_def, submap'_def, isSubmapOfBy_def and
   isSubmapOf_def (HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml). *)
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

val _ = emit "splitLookup_def_typed" "splitLookup_def";
val _ = emit "compare_def_typed" "compare_def";
val _ = emit "submapPrime_def_typed" "submap'_def";
val _ = emit "isSubmapOfBy_def_typed" "isSubmapOfBy_def";
val _ = emit "isSubmapOf_def_typed" "isSubmapOf_def";
