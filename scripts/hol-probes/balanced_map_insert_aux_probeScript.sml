load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib BasicProvers comparisonTheory pred_setTheory finite_mapTheory arithmeticTheory balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported_bm label name =
  case DB.lookup {Thy="balanced_map",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = emit_exported_bm "lookup_insert_typed" "lookup_insert";
val _ = emit_exported_bm "insertR_thm_typed" "insertR_thm";
val _ = emit_exported_bm "insertMax_thm_typed" "insertMax_thm";
val _ = emit_exported_bm "insertMin_thm_typed" "insertMin_thm";
