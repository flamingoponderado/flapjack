(* Typed original `v2word_def` from panPropsScript.sml:10. *)
load "bossLib"; load "preamble"; load "panPropsTheory";
open HolKernel Parse bossLib preamble panPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show "v2word_def_typed" panPropsTheory.v2word_def;
