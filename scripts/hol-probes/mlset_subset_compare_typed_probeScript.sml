(* Typed captures for mlset isSubset_def and compare_def
   (cakeml/basis/pure/mlsetScript.sml). *)
load "mlsetTheory";
open HolKernel Parse boolLib bossLib mlsetTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "mlset", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in mlset>\n");

val _ = emit "isSubset_def_typed" "isSubset_def";
val _ = emit "compare_def_typed" "compare_def";
