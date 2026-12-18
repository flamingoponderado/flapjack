(* Typed captures for HOL finite_maps `pair_cmp_def` and misc `TotOrd_pair_cmp`. *)
load "preamble";
load "miscTheory";
load "comparisonTheory";
open HolKernel Parse boolLib bossLib;
open preamble miscTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

val _ = show "pair_cmp_def_typed" (DB.lookup {Thy="comparison",Name="pair_cmp_def"} |> valOf |> fst);
val _ = show "TotOrd_pair_cmp_typed" (DB.lookup {Thy="misc",Name="TotOrd_pair_cmp"} |> valOf |> fst);
