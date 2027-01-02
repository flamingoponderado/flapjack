(* Typed captures for comparison order theorems. *)
load "comparisonTheory";
open HolKernel Parse boolLib bossLib comparisonTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_thm label th =
  (print (label ^ "=");
   app (fn h => (print_term h; print " ==> ")) (hyp th);
   print_term (concl th); print "\n");

val _ = emit_thm "list_cmp_good_typed" comparisonTheory.list_cmp_good;
val _ = emit_thm "pair_cmp_good_typed" comparisonTheory.pair_cmp_good;
val _ = emit_thm "list_cmp_equal_list_rel_typed"
  comparisonTheory.list_cmp_equal_list_rel;

val _ = OS.Process.exit OS.Process.success;
