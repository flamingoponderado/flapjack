(* Typed capture for balanced_map fromList_thm. *)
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

val _ = emit_exported "fromList_thm_typed" "fromList_thm";

val _ = OS.Process.exit OS.Process.success;
