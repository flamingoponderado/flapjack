(* Typed capture for stackPropsScript's semantics_Terminate_IMP_PREFIX, the
   StackSem observational-semantics prefix fact.  The theory is built in the
   pinned CakeML tree; see scripts/hol-probes/README.md. *)
load "preamble";
load "stackPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open stackPropsTheory stackSemTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "semantics_Terminate_IMP_PREFIX_typed"
  stackPropsTheory.semantics_Terminate_IMP_PREFIX;
val _ = emit "semantics_Diverge_IMP_LPREFIX_typed"
  stackPropsTheory.semantics_Diverge_IMP_LPREFIX;
