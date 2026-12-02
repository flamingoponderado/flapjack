(* Typed original `gc_bij_ok_def` from wordSemScript.sml:199-201. *)
load "preamble";
load "wordSemTheory";
open HolKernel Parse boolLib bossLib;
open preamble wordSemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show "gc_bij_ok_def_typed" wordSemTheory.gc_bij_ok_def;
