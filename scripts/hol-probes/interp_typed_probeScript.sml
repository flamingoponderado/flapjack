(* Typed captures for the functional big-step interpreter declarations
   (interpScript.sml) used by funBigStepEquivScript and bigSmallEquivScript. *)
load "preamble";
load "interpTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open interpTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "run_eval_spec_lem_typed" interpTheory.run_eval_spec_lem;
val _ = emit "run_eval_spec_typed" interpTheory.run_eval_spec;
val _ = emit "evaluate_run_eval_typed" interpTheory.evaluate_run_eval;
val _ = emit "evaluate_run_eval_list_typed" interpTheory.evaluate_run_eval_list;
val _ = emit "evaluate_run_eval_match_typed" interpTheory.evaluate_run_eval_match;
val _ = emit "result_bind_def_typed" interpTheory.result_bind_def;
val _ = emit "result_return_def_typed" interpTheory.result_return_def;
val _ = emit "result_raise_def_typed" interpTheory.result_raise_def;
val _ = emit "get_store_def_typed" interpTheory.get_store_def;
val _ = emit "set_store_def_typed" interpTheory.set_store_def;
val _ = emit "dec_clock_def_typed" interpTheory.dec_clock_def;
val _ = emit "remove_lambda_pair_typed" interpTheory.remove_lambda_pair;
val _ = emit "fst_lem_typed" interpTheory.fst_lem;
val _ = emit "getOpClass_opClass_typed" interpTheory.getOpClass_opClass;
val _ = emit "run_eval_def_typed" interpTheory.run_eval_def;
val _ = emit "run_eval_dec_def_typed" interpTheory.run_eval_dec_def;
val _ = emit "run_eval_decs_spec_typed" interpTheory.run_eval_decs_spec;
val _ = emit "evaluate_dec_run_eval_dec_typed" interpTheory.evaluate_dec_run_eval_dec;
val _ = emit "evaluate_decs_run_eval_decs_typed" interpTheory.evaluate_decs_run_eval_decs;
