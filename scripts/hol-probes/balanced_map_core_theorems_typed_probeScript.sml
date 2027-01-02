(* Typed captures for the balanced_map core theorem group: member_thm,
   empty_thm and singleton_thm. *)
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

val _ = emit_exported "member_thm_typed" "member_thm";
val _ = emit_exported "empty_thm_typed" "empty_thm";
val _ = emit_exported "singleton_thm_typed" "singleton_thm";

val _ = OS.Process.exit OS.Process.success;
