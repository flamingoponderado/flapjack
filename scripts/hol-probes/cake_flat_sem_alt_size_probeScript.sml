load "flatSemTheory";
open HolKernel Parse boolLib bossLib;
val _ = Globals.linewidth := 1000000;
fun show_thm label th =
  if null (hyp th) then (print label; Lib.with_flag (Globals.show_types,true) print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show_thm "exp_alt_size_typed=" flatSemTheory.exp_alt_size_def;
val _ = show_thm "dec_alt_size_typed=" flatSemTheory.dec_alt_size_def;
val _ = show_thm "the_Litv_Float64_typed=" flatSemTheory.the_Litv_Float64_def;
val _ = show_thm "exp6_alt_size_typed=" flatSemTheory.exp6_alt_size;
val _ = show_thm "pmatch_rows_Match_exp_alt_size_typed=" flatSemTheory.pmatch_rows_Match_exp_alt_size;
