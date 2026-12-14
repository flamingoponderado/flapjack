(* Typed source declarations for mloption (task 273). *)
load "preamble";
load "mloptionTheory";
open HolKernel Parse boolLib bossLib;
open preamble mloptionTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="mloption",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by mloption")
  | SOME (th,_) => show label th;

val _ = emit "getOpt_def_typed" "getOpt_def";
val _ = emit "filter_def_typed" "filter_def";
val _ = emit "mapPartial_def_typed" "mapPartial_def";
val _ = emit "compose_def_typed" "compose_def";
val _ = emit "composePartial_def_typed" "composePartial_def";
val _ = emit "compare_def_typed" "compare_def";
