(* Typed captures for finite-map fmap_rel lemmas used by balanced_map compare. *)
load "finite_mapTheory";
open HolKernel Parse boolLib bossLib finite_mapTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit_thm label th =
  (print (label ^ "=");
   app (fn h => (print_term h; print " ==> ")) (hyp th);
   print_term (concl th); print "\n");

val _ = emit_thm "fmap_rel_OPTREL_FLOOKUP_typed"
  finite_mapTheory.fmap_rel_OPTREL_FLOOKUP;
val _ = emit_thm "fmap_rel_FLOOKUP_imp_typed"
  finite_mapTheory.fmap_rel_FLOOKUP_imp;
val _ = emit_thm "fmap_rel_FUPDATE_same_typed"
  finite_mapTheory.fmap_rel_FUPDATE_same;

val _ = OS.Process.exit OS.Process.success;
