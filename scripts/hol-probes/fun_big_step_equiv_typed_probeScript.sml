(* Typed captures for funBigStepEquivScript.sml. *)
load "preamble";
load "funBigStepEquivTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open funBigStepEquivTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "list_result_INJ_typed"
  funBigStepEquivTheory.list_result_INJ;
val _ = emit "evaluate_eq_run_eval_list_typed"
  funBigStepEquivTheory.evaluate_eq_run_eval_list;
val _ = emit "functional_evaluate_list_typed"
  funBigStepEquivTheory.functional_evaluate_list;
val _ = emit "functional_evaluate_match_typed"
  funBigStepEquivTheory.functional_evaluate_match;
val _ = emit "evaluate_decs_eq_run_eval_decs_typed"
  funBigStepEquivTheory.evaluate_decs_eq_run_eval_decs;
val _ = emit "functional_evaluate_decs_typed"
  funBigStepEquivTheory.functional_evaluate_decs;
val _ = emit "functional_evaluate_typed"
  funBigStepEquivTheory.functional_evaluate;
