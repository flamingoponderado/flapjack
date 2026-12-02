(* Typed source typing for typeSystem's tscheme_inst2_def and weak_tenv_def. *)
load "preamble";
load "typeSystemTheory";
open HolKernel Parse boolLib bossLib;
open preamble typeSystemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="typeSystem",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by typeSystem")
  | SOME (th,_) => show label th;

val _ = emit "tscheme_inst2_def_typed" "tscheme_inst2_def";
val _ = emit "weak_tenv_def_typed" "weak_tenv_def";
