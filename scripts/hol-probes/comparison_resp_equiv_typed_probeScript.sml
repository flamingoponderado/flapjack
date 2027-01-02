(* Typed captures for comparisonTheory resp_equiv_def and resp_equiv2_def. *)
load "comparisonTheory";
open HolKernel Parse boolLib bossLib;
open comparisonTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported label name =
  case DB.lookup {Thy="comparison",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = emit_exported "resp_equiv_def_typed" "resp_equiv_def";
val _ = emit_exported "resp_equiv2_def_typed" "resp_equiv2_def";

val _ = OS.Process.exit OS.Process.success;
