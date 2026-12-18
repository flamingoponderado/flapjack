(* Typed source typing for misc's token lemmas ported over tokensHOL:
   EVERY_TOKENS, TOKENS_unchanged and TOKENS_FLAT_MAP_SNOC. *)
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

val _ = emit "EVERY_TOKENS_typed" "EVERY_TOKENS";
val _ = emit "TOKENS_unchanged_typed" "TOKENS_unchanged";
val _ = emit "TOKENS_FLAT_MAP_SNOC_typed" "TOKENS_FLAT_MAP_SNOC";
