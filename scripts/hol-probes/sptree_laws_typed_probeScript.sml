(* Typed captures for the empty-tree laws of sptreeScript.sml. *)
load "sptreeTheory";
open HolKernel Parse boolLib bossLib sptreeTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "sptree", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in sptree>\n");

val _ = emit "sptree_wf_LN_typed" "wf_LN";
val _ = emit "sptree_inter_LN_typed" "inter_LN";
val _ = emit "sptree_union_LN_typed" "union_LN";
val _ = emit "sptree_subspt_refl_typed" "subspt_refl";
val _ = emit "sptree_subspt_LN_typed" "subspt_LN";
val _ = emit "sptree_map_LN_typed" "map_LN";
val _ = emit "sptree_size_zero_empty_typed" "size_zero_empty";
