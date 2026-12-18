(* Typed source captures for the HOL location ordering declarations. *)
load "locationTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");

val _ = show "locnrow_def_typed" locationTheory.locnrow_def;
val _ = show "locncol_def_typed" locationTheory.locncol_def;
val _ = show "locnle_def_typed" locationTheory.locnle_def;
val _ = show "locsle_def_typed" locationTheory.locsle_def;
val _ = show "locnle_REFL_typed" locationTheory.locnle_REFL;
val _ = show "locnle_total_typed" locationTheory.locnle_total;
val _ = show "locnle_ANTISYM_typed" locationTheory.locnle_ANTISYM;
val _ = show "locnle_TRANS_typed" (DISCH_ALL locationTheory.locnle_TRANS);
val _ = show "locnle_end_typed" locationTheory.locnle_end;
val _ = show "locnle_unknown_typed" locationTheory.locnle_unknown;
val _ = show "locsle_REFL_typed" locationTheory.locsle_REFL;
val _ = show "locsle_total_typed" locationTheory.locsle_total;
val _ = show "locsle_TRANS_typed" (DISCH_ALL locationTheory.locsle_TRANS);
