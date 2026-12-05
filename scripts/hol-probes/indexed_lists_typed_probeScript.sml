(* Typed source declarations for HOL indexedListsTheory at the pinned HOL
   revision (the `MAPi`/`FOLDRi` layer used by `mllistScript.sml`). *)
load "bossLib";
load "indexedListsTheory";
open HolKernel Parse boolLib bossLib;
open indexedListsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun fetch1 name = DB.lookup {Thy="indexedLists",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun emit label name =
  case fetch1 name of
    NONE => raise Fail (label ^ " is not exported by indexedLists")
  | SOME (th,_) => show label th;

val _ = emit "FOLDRi_def_typed" "FOLDRi_def";
val _ = emit "FOLDR_MAPi_typed" "FOLDR_MAPi";
val _ = emit "FOLDRi_APPEND_typed" "FOLDRi_APPEND";
