(* Typed source typing for misc's least_from_thm. *)
load "preamble";
load "miscTheory";
open HolKernel Parse boolLib bossLib;
open preamble miscTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="misc",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by misc")
  | SOME (th,_) => show label th;

val _ = emit "least_from_thm_typed" "least_from_thm";
val _ = emit "SUC_LEAST_typed" "SUC_LEAST";
val _ = emit "find_index_LEAST_EL_typed" "find_index_LEAST_EL";
val _ = emit "CONCAT_FIELDS_typed" "CONCAT_FIELDS";
val _ = emit "LENGTH_FIELDS_typed" "LENGTH_FIELDS";
