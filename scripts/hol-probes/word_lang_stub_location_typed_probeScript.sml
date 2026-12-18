(* Typed source typing for wordLang's stub-location numerals:
   raise_stub_location_eq and store_consts_stub_location_eq. *)
load "preamble";
load "wordLangTheory";
open HolKernel Parse boolLib bossLib;
open preamble wordLangTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="wordLang",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by wordLang")
  | SOME (th,_) => show label th;

val _ = emit "raise_stub_location_eq_typed" "raise_stub_location_eq";
val _ = emit "store_consts_stub_location_eq_typed" "store_consts_stub_location_eq";
