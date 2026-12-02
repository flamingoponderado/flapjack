(* Typed source typing for misc's string-carrier FIELDS/splitlines theorems
   (HOL string = char list). *)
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

val _ = emit "FIELDS_next_typed" "FIELDS_next";
val _ = emit "FIELDS_full_typed" "FIELDS_full";
val _ = emit "splitlines_eq_nil_typed" "splitlines_eq_nil";
val _ = emit "splitlines_CONS_FST_SPLITP_typed" "splitlines_CONS_FST_SPLITP";
val _ = emit "splitlines_next_typed" "splitlines_next";
val _ = emit "FLAT_MAP_TOKENS_FIELDS_typed" "FLAT_MAP_TOKENS_FIELDS";
