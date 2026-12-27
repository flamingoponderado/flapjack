(* Typed captures for alt_semanticsScript.sml. *)
load "preamble";
load "alt_semanticsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = emit "big_step_semantics_typed" alt_semanticsTheory.big_step_semantics;
val _ = emit "small_step_semantics_typed" alt_semanticsTheory.small_step_semantics;
val _ = emit "itree_semantics_typed" alt_semanticsTheory.itree_semantics;
