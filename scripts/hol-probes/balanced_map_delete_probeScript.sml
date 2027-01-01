load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib;
open balanced_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported label name =
  case DB.lookup {Thy="balanced_map",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = emit_exported "deleteFindMax_def_typed" "deleteFindMax_def";
val _ = emit_exported "deleteFindMin_def_typed" "deleteFindMin_def";
val _ = emit_exported "glue_def_typed" "glue_def";
val _ = emit_exported "delete_def_typed" "delete_def";
val _ = emit_exported "deleteFindMin_thm_typed" "deleteFindMin";
val _ = emit_exported "deleteFindMax_thm_typed" "deleteFindMax";
val _ = emit_exported "glue_thm_typed" "glue_thm";
val _ = emit_exported "delete_thm_typed" "delete_thm";
val _ = emit_exported "lookup_delete_typed" "lookup_delete";
