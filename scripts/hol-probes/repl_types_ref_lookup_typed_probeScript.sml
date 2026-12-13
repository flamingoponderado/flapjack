(* Typed source typing for repl_types' ref_lookup_ok_def. *)
load "preamble";
load "repl_typesTheory";
open HolKernel Parse boolLib bossLib;
open preamble repl_typesTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="repl_types",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by repl_types")
  | SOME (th,_) => show label th;

val _ = emit "ref_lookup_ok_def_typed" "ref_lookup_ok_def";

(* Task 273: the store-assign preservation theorems. *)
val _ = emit "ref_lookup_ok_store_assign_typed" "ref_lookup_ok_store_assign";
val _ = emit "ref_lookup_ok_store_assign_exn_typed" "ref_lookup_ok_store_assign_exn";
