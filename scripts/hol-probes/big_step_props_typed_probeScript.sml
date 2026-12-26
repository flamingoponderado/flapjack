(* Typed captures for bigStepPropsScript.sml. *)
load "preamble";
load "bigStepPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "bigStepProps", Name = name} of
    NONE => raise Fail (label ^ " is not exported by bigStepProps")
  | SOME (th, _) => show label th;

val _ = emit "evaluate_no_new_types_exns_typed"
  "evaluate_no_new_types_exns";
val _ = emit "opClass_11_typed" "opClass_11";
val _ = emit "evaluate_ignores_types_exns_eval_typed"
  "evaluate_ignores_types_exns_eval";
val _ = emit "evaluate_dec_eval_state_typed" "evaluate_dec_eval_state";
val _ = emit "big_evaluate_io_events_mono_typed"
  "big_evaluate_io_events_mono";
val _ = emit "evaluate_dec_io_events_mono_typed"
  "evaluate_dec_io_events_mono";
