(* Typed captures for bigStepScript.sml. *)
load "preamble";
load "bigStepTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "opClass_rules_typed" bigStepTheory.opClass_rules;
val _ = emit "evaluate_rules_typed" bigStepTheory.evaluate_rules;
val _ = emit "evaluate_dec_rules_typed" bigStepTheory.evaluate_dec_rules;
val _ = emit "dec_diverges_rules_typed" bigStepTheory.dec_diverges_rules;
val _ = emit "evaluate_dec_cases_typed" bigStepTheory.evaluate_dec_cases;
