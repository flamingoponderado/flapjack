(* Typed capture for ffiScript.sml `trace_oracle_def`: the trace-replay oracle. *)
load "preamble";
load "ffiTheory";
open HolKernel Parse boolLib bossLib preamble ffiTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "ffi", Name = name} of
    SOME (th, _) => show label th
  | NONE => print (label ^ "=<not found in ffi>\n");

val _ = emit "trace_oracle_def_typed" "trace_oracle_def";
