(* Typed source declaration for word_alloc's check_colouring_ok_alt (task 273).

   The definition is never used anywhere in cakeml/, so its type variables are
   only recoverable from a typed capture.
*)
load "preamble";
load "word_allocTheory";
open HolKernel Parse boolLib bossLib;
open preamble word_allocTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="word_alloc",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by word_alloc")
  | SOME (th,_) => show label th;

val _ = emit "check_colouring_ok_alt_def_typed" "check_colouring_ok_alt_def";
