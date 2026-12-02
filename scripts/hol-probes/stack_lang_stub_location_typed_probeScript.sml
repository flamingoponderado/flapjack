(* Typed source typing for stackLang's stub-location numerals:
   store_consts_stub_location_def, gc_stub_location_eq and
   store_consts_stub_location_eq. *)
load "preamble";
load "stackLangTheory";
open HolKernel Parse boolLib bossLib;
open preamble stackLangTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="stackLang",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by stackLang")
  | SOME (th,_) => show label th;

val _ = emit "store_consts_stub_location_def_typed" "store_consts_stub_location_def";
val _ = emit "gc_stub_location_eq_typed" "gc_stub_location_eq";
val _ = emit "store_consts_stub_location_eq_typed" "store_consts_stub_location_eq";
