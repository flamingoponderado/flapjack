(* Typed source statement for misc's finite-map inverse uniqueness lemma.
   The misc_typed_probe run aborts while replaying the `[local]` statements at
   its end, so this lemma gets a dedicated probe. *)
load "preamble";
load "miscTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
fun show_thm label th =
  if null (hyp th) then (print label; Lib.with_flag (Globals.show_types,true) print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show_thm "fmap_linv_unique_typed=" miscTheory.fmap_linv_unique;
