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

val _ = emit_exported "foldrWithKey_def_typed" "foldrWithKey_def";
val _ = emit_exported "toAscList_def_typed" "toAscList_def";
val _ = emit_exported "mapWithKey_def_typed" "mapWithKey_def";
val _ = emit_exported "map_def_typed" "map_def";
val _ = emit_exported "every_def_typed" "every_def";
val _ = emit_exported "exists_def_typed" "exists_def";
