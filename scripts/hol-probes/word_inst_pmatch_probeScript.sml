(* Typed original `pmatch` equations for the `word_inst` selector passes. *)
load "bossLib"; load "preamble"; load "word_instTheory";
open HolKernel Parse bossLib preamble word_instTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
fun show label th = if null (hyp th) then
  (print (label ^ "="); print_term (concl th); print "\n")
  else raise Fail (label ^ " has hypotheses");
val _ = show "convert_sub_pmatch_typed" word_instTheory.convert_sub_pmatch;
val _ = show "op_consts_pmatch_typed" word_instTheory.op_consts_pmatch;
val _ = show "pull_exp_pmatch_typed" word_instTheory.pull_exp_pmatch;
val _ = show "is_Lookup_CurrHeap_pmatch_typed" word_instTheory.is_Lookup_CurrHeap_pmatch;
val _ = show "inst_select_exp_pmatch_typed" word_instTheory.inst_select_exp_pmatch;
val _ = show "inst_select_pmatch_typed" word_instTheory.inst_select_pmatch;
val _ = show "three_to_two_reg_pmatch_typed" word_instTheory.three_to_two_reg_pmatch;
