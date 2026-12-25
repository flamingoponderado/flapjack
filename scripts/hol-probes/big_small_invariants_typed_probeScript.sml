(* Typed captures for bigSmallInvariantsScript.sml. *)
load "preamble";
load "bigSmallInvariantsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case DB.lookup {Thy = "bigSmallInvariants", Name = name} of
    NONE => raise Fail (label ^ " is not exported by bigSmallInvariants")
  | SOME (th, _) => show label th;

fun emitType label term =
  (print (label ^ "=");
   print (type_to_string (type_of (Parse.Term [QUOTE term])));
   print "\n");

val _ = emitType "evaluate_ctxt_type_typed"
  "bigSmallInvariants$evaluate_ctxt";
val _ = emit "evaluate_ctxt_rules_typed" "evaluate_ctxt_rules";
val _ = emitType "evaluate_ctxts_type_typed"
  "bigSmallInvariants$evaluate_ctxts";
val _ = emit "evaluate_ctxts_rules_typed" "evaluate_ctxts_rules";
val _ = emitType "evaluate_state_type_typed"
  "bigSmallInvariants$evaluate_state";
val _ = emit "evaluate_state_rules_typed" "evaluate_state_rules";
val _ = emit "lift_dec_result_def_typed" "lift_dec_result_def";
val _ = emitType "evaluate_dec_ctxt_type_typed"
  "bigSmallInvariants$evaluate_dec_ctxt";
val _ = emit "evaluate_dec_ctxt_rules_typed" "evaluate_dec_ctxt_rules";
val _ = emitType "evaluate_dec_ctxts_type_typed"
  "bigSmallInvariants$evaluate_dec_ctxts";
val _ = emit "evaluate_dec_ctxts_rules_typed" "evaluate_dec_ctxts_rules";
val _ = emitType "evaluate_dec_state_type_typed"
  "bigSmallInvariants$evaluate_dec_state";
val _ = emit "evaluate_dec_state_rules_typed" "evaluate_dec_state_rules";
