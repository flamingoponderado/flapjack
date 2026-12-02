(* Typed source typing for repl_types' type_v_invert_strlit and type_v_invert_exn. *)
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

val _ = emit "type_v_invert_strlit_typed" "type_v_invert_strlit";
val _ = emit "type_v_invert_exn_typed" "type_v_invert_exn";
