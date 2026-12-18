(* Typed original clock lemmas of loopSemScript.sml. *)
load "bossLib"; load "preamble"; load "loopSemTheory";
open HolKernel Parse bossLib preamble loopSemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show "fix_clock_IMP_LESS_EQ_typed" loopSemTheory.fix_clock_IMP_LESS_EQ;
val _ = show "set_vars_clock_typed" loopSemTheory.set_vars_clock;
