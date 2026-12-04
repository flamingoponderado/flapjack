(* Typed capture for lprefix_lub$less_opt_def (lprefix_lubScript.sml:17-20),
   the option comparison used by the Pancake `pan_itreeEquivProof`
   `not_less_opt_lemma`. *)
load "bossLib";
load "lprefix_lubTheory";
open HolKernel Parse boolLib bossLib lprefix_lubTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit_exported label name =
  case DB.lookup {Thy="lprefix_lub",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

val _ = emit_exported "less_opt_def_typed" "less_opt_def";
