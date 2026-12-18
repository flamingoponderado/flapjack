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

val _ = emit_exported "insertMax_def_typed" "insertMax_def";
val _ = emit_exported "insertMin_def_typed" "insertMin_def";
val _ = emit_exported "insertR_def_typed" "insertR_def";
val _ = emit_exported "trim_help_greater_def_typed" "trim_help_greater_def";
val _ = emit_exported "trim_help_lesser_def_typed" "trim_help_lesser_def";
val _ = emit_exported "trim_help_middle_def_typed" "trim_help_middle_def";
val _ = emit_exported "trim_def_typed" "trim_def";
val _ = emit_exported "link_def_typed" "link_def";
val _ = emit_exported "link2_def_typed" "link2_def";
val _ = emit_exported "filterLt_help_def_typed" "filterLt_help_def";
val _ = emit_exported "filterLt_def_typed" "filterLt_def";
val _ = emit_exported "filterGt_help_def_typed" "filterGt_help_def";
val _ = emit_exported "filterGt_def_typed" "filterGt_def";
val _ = emit_exported "hedgeUnion_def_typed" "hedgeUnion_def";
val _ = emit_exported "union_def_typed" "union_def";
val _ = emit_exported "hedgeUnionWithKey_def_typed" "hedgeUnionWithKey_def";
val _ = emit_exported "unionWithKey_def_typed" "unionWithKey_def";
val _ = emit_exported "unionWith_def_typed" "unionWith_def";
val _ = emit_exported "filterWithKey_def_typed" "filterWithKey_def";
val _ = emit_exported "filter_def_typed" "filter_def";
