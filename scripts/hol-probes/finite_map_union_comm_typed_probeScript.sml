(* Typed capture for the finite_map theorem `FUNION_COMM`.  Unlike the other
   finite-map probes this one needs no CakeML theory: the statement only
   mentions `FUNION`, `FDOM` and `DISJOINT`, all of which come from the pinned
   HOL `finite_mapTheory`, so the probe loads that theory from the HOL tree
   directly and runs in `$hol_dir/src/finite_maps`.  The capture supports
   source review of the Lean `union_comm` counterpart; it does not establish
   cross-language equivalence. *)
load "finite_mapTheory";
open HolKernel Parse boolLib bossLib;
open finite_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported label name =
  case DB.lookup {Thy="finite_map",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = emit_exported "FUNION_COMM_typed" "FUNION_COMM";
