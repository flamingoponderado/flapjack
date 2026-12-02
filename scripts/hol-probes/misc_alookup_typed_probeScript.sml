(* Typed source declarations for misc association-list / finite-map lookups
   (task 273).  ALOOKUP_MAP_FST_INJ_SOME (:3547) is the map-under-injective-key
   lemma ported as alookupMapFstInjSome; flookup_update_list_none (:2166) and
   flookup_update_list_some (:2180) are the FUPDATE_LIST lookup lemmas.
*)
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

val _ = emit "ALOOKUP_MAP_FST_INJ_SOME_typed" "ALOOKUP_MAP_FST_INJ_SOME";
val _ = emit "flookup_update_list_none_typed" "flookup_update_list_none";
val _ = emit "flookup_update_list_some_typed" "flookup_update_list_some";
