(* Typed source declarations for set_relation `domain`/`range`/`rrestrict`
   (set_relationScript.sml:35-88) and the misc lemmas that use them
   (miscScript.sml:2210-2224). *)
load "preamble";
load "set_relationTheory";
load "miscTheory";
open HolKernel Parse boolLib bossLib;
open preamble set_relationTheory miscTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label thy name =
  case DB.lookup {Thy=thy,Name=name} of
    NONE => raise Fail (label ^ " is not exported by " ^ thy)
  | SOME (th,_) => show label th;

val _ = emit "domain_def_typed" "set_relation" "domain_def";
val _ = emit "range_def_typed" "set_relation" "range_def";
val _ = emit "rrestrict_def_typed" "set_relation" "rrestrict_def";
val _ = emit "domain_rrestrict_subset_typed" "misc" "domain_rrestrict_subset";
val _ = emit "range_rrestrict_subset_typed" "misc" "range_rrestrict_subset";
